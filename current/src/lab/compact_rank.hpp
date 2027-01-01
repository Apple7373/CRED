#pragma once
#include "delta_rank.hpp"
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__)) && !defined(LAB_COMPACT_SCALAR)
#include <immintrin.h>
#define LAB_COMPACT_AVX 1
#endif

namespace lab::compact {
// Inverse bit numbering makes a variable left shift put every membership
// flag in the sign bit. A movemask passes all eight flags to a 2 KiB LUT.
// Selected lanes retain their order, even in the presence of distance ties.
using U=uint64_t;
inline constexpr auto positions=[](){
    array<array<uint8_t,8>,256> p{};
    for(unsigned j=0;j<256;j++){
        unsigned n=0;
        for(unsigned i=0;i<8;i++)if((j>>i)&1u)p[j][n++]=i;
    }
    return p;
}();
struct Reader{
    const DeltaMap& m;
    vector<int> flags;
    V posts=0;
    static constexpr V width=256;
    static bool accelerated(){
#ifdef LAB_COMPACT_AVX
        return __builtin_cpu_supports("avx2")&&__builtin_cpu_supports("popcnt");
#else
        return false;
#endif
    }
    Reader(const DeltaMap& m,const vector<V>& ids):m(m),flags(1+(m.n>>5)){
        static_assert(sizeof(int)==4);
        check(m.n&&m.shift>0&&m.shift<=30&&m.length,"bad compact prefix");
        for(V a:ids)change('i',a);
    }
    void change(char op,V x){
        if(!x||x>m.n||(op!='i'&&op!='d'))throw invalid_argument("invalid compact change");
        auto& a=flags[x>>5];
        V mask=V(1)<<(31-(x&31));
        if(bool(V(a)&mask)==(op=='i'))throw invalid_argument("invalid compact state");
        a^=int(mask);if(op=='i')++posts;else --posts;
    }
    V bit(V x)const{return (V(flags[x>>5])<<(x&31))>>31;}
    size_t bytes()const{return sizeof(*this)+m.bytes()+4*flags.capacity();}
    template<bool Extra>
    inline bool simple(const V* p,V index,V goal,V len,Answer& out)const{
        V got=0,d=0;
        out.resize(min(goal,len));
        for(V j=0;j<len;j++){
            V a=p[j];if(!a){out.resize(got);return true;}
            V id=a&m.mask,step=a>>m.shift;
            d+=step;
            if constexpr(Extra)if(step==m.escape)d=m.large[index++];
            out[got]={d,id};got+=bit(id);
            if(got==goal)return true;
        }
        out.resize(got);return false;
    }
#ifdef LAB_COMPACT_AVX
    template<V Batch,bool Conditional,bool Extra>
    __attribute__((target("avx2,popcnt"))) bool select(const V* p,V index,V goal,V len,Answer& out)const{
        static_assert(Batch==1||Batch==2||Batch==4);
        constexpr V step=8*Batch;
        // At entry to a batch we have at most goal-1 hits. Excess lanes
        // of a packed store are either overwritten or never observed.
        alignas(64) V id[width+step],dist[width+step];
        __m256i carry=_mm256_setzero_si256();
        const auto mask=_mm256_set1_epi32(m.mask),last=_mm256_set1_epi32(7);
        const auto low=_mm256_set1_epi32(31);
        V got=0,j=0;
        for(;len-j>=step;j+=step){
#pragma GCC unroll 4
            for(V u=0;u<Batch;u++){
                auto w=_mm256_loadu_si256((const __m256i*)(p+j+8*u));
                auto x=_mm256_and_si256(w,mask);
                auto a=_mm256_i32gather_epi32(flags.data(),_mm256_srli_epi32(x,5),4);
                auto s=_mm256_sllv_epi32(a,_mm256_and_si256(x,low));
                V select=_mm256_movemask_ps(_mm256_castsi256_ps(s));
                auto delta=_mm256_srl_epi32(w,_mm_cvtsi32_si128(m.shift));
                __m256i values;
                bool rare=false;
                if constexpr(Extra){
                    auto z=_mm256_cmpeq_epi32(delta,_mm256_set1_epi32(m.escape));
                    rare=!_mm256_testz_si256(z,z);
                }
                if(rare){
                    // Absolute distances in the spill stream interrupt a
                    // prefix sum. Repair only this eight-element group.
                    V d=_mm256_extract_epi32(carry,0);
                    alignas(32) V b[8];
                    for(V t=0;t<8;t++){
                        V v=p[j+8*u+t]>>m.shift;
                        b[t]=d=v==m.escape?m.large[index++]:v+d;
                    }
                    values=_mm256_load_si256((const __m256i*)b);
                    carry=_mm256_set1_epi32(d);
                }else{
                    auto y=_mm256_add_epi32(delta,_mm256_slli_si256(delta,4));
                    y=_mm256_add_epi32(y,_mm256_slli_si256(y,8));
                    auto l=_mm256_shuffle_epi32(_mm256_permute2x128_si256(y,y,0x08),255);
                    y=_mm256_add_epi32(y,l);
                    values=_mm256_add_epi32(y,carry);
                    // Only the add of the eight-element block sum is on
                    // the loop-carried dependency path.
                    carry=_mm256_add_epi32(carry,_mm256_permutevar8x32_epi32(y,last));
                }
                if(!Conditional||select){
                    auto bytes=_mm_loadl_epi64((const __m128i*)positions[select].data());
                    auto lanes=_mm256_cvtepu8_epi32(bytes);
                    _mm256_storeu_si256((__m256i*)(id+got),_mm256_permutevar8x32_epi32(x,lanes));
                    _mm256_storeu_si256((__m256i*)(dist+got),_mm256_permutevar8x32_epi32(values,lanes));
                    got+=popcount(select);
                }
            }
            if(got>=goal)break;
        }
        // Process at most one short tail. A zero word is not a graph
        // vertex. A zero at the end certifies exhaustion of this component.
        V d=_mm256_extract_epi32(carry,0);
        for(;got<goal&&j<len;j++){
            V a=p[j],x=a&m.mask,u=a>>m.shift;
            d+=u;
            if constexpr(Extra)if(u==m.escape)d=m.large[index++];
            id[got]=x;dist[got]=d;got+=bit(x);
        }
        V n=min(got,goal);out.resize(n);
        for(V i=0;i<n;i++)out[i]={dist[i],id[i]};
        return n==goal||!p[len-1];
    }
#endif
    // Mode 2 is scalar. Modes 3/4 use one vector, 5 uses two, 6 uses four
    // and 7 skips empty flag masks. All except 3 prefetch a mean-length row.
    template<V Mode>bool attempt(V q,V k,Answer& out,V cap=UINT32_MAX)const{
        static_assert(Mode>=2&&Mode<=7);
        if(!q||q>m.n||!k)throw invalid_argument("compact request");
        out.clear();V goal=min(posts,k),len=min(m.length,cap);
        if(!goal)return true;
        if(!len)return false;
        const V* p=m.words.data()+size_t(q-1)*m.length;
#if defined(__GNUC__) || defined(__clang__)
        if constexpr(Mode!=3){
            V span=min<U>(len,(U(goal)*m.n+posts-1)/posts);
            for(V i=0;i<span;i+=16)__builtin_prefetch(p+i,0,3);
            __builtin_prefetch(p+span-1,0,3);
            __builtin_prefetch(m.start.data()+q,0,3);
        }
#endif
        V pos=m.start[q];bool extra=pos!=m.start[q+1];
#ifdef LAB_COMPACT_AVX
        if constexpr(Mode>2){
            constexpr V B=Mode==6?4:Mode>=5?2:1;
            if(goal<=width&&len>=8*B&&accelerated()){
                if(extra)return select<B,Mode==7,true>(p,pos,goal,len,out);
                return select<B,Mode==7,false>(p,pos,goal,len,out);
            }
        }
#endif
        if(extra)return simple<true>(p,pos,goal,len,out);
        return simple<false>(p,pos,goal,len,out);
    }
};
} // namespace lab::compact
