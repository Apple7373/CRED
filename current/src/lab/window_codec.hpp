#pragma once
#include "window_pack.hpp"
#if defined(__SSE4_1__) && defined(__SSSE3__)
#include <immintrin.h>
#endif
namespace lab::window_codec{
using namespace window_pack;
using U=uint64_t;
constexpr V K=(1u<<24)-1;
struct Entry{
    U packed=0;
    static constexpr V maxcut=(1u<<19)-1;
    Entry(V d,V i,V j,V code,V lower){
        if(!d||d>=32768||i>=2048||j>=2048||code>255||lower>maxcut)throw overflow_error("window descriptor");
        packed=U(d)|(U(i)<<15)|(U(j)<<26)|(U(code)<<37)|(U(lower)<<45);
    }
    V cell()const{return V(packed)&32767;}
    V a()const{return (packed>>15)&2047;}
    V b()const{return (packed>>26)&2047;}
    V code()const{return (packed>>37)&255;}
    V floor()const{return packed>>45;}
};
static_assert(sizeof(Entry)==8);
inline V encode(const Slice& i,const Slice& j,V width){
    if(width<=4)return patterns().encode(i.offset,j.offset,width);
    if(width>163)throw overflow_error("slice length");
    return 92+width;
}
inline V length(V code){
    return code<Patterns::limit?patterns().table[code].count:code-92;
}
template<V B>struct Shifts{
    static_assert(B==3||B==4);
    struct alignas(32) Pair{uint8_t a[16],b[16];};
    Pair pair[Patterns::limit];
    Shifts(){
        auto& p=patterns();
        for(V i=0;i<p.limit;++i){
            auto& h=p.table[i];
            // Inactive lanes repeat a genuine pair; in particular the
            // first destination offset is not necessarily equal to zero.
            for(V j=0;j<4;++j)for(V k=0;k<4;++k){
                V t=j<h.count?j:0;
                pair[i].a[4*j+k]=k>=B?0x80:B*h.a[t]+k;
                pair[i].b[4*j+k]=k>=B?0x80:B*h.b[t]+k;
            }
        }
    }
};
template<V B>alignas(64) inline const Shifts<B> shifts;
template<V B>inline void write(uint8_t* bytes,D w){
    static_assert(B==3||B==4);
    if constexpr(B==3)w=min(w,K);
    for(V j=0;j<B;++j)bytes[j]=uint8_t(w>>(8*j));
}
template<V B>inline D read(const uint8_t* bytes){
    D w=0;
    for(V j=0;j<B;++j)w|=D(bytes[j])<<(8*j);
    return w;
}
template<V B>inline D scalar(const uint8_t* a,const uint8_t* b,V code){
    D best=INF;
    if(code<Patterns::limit){
        auto& p=patterns().table[code];
        for(V j=0;j<p.count;++j)best=min(best,D(read<B>(a+B*p.a[j])+read<B>(b+B*p.b[j])));
    }else{
        for(V i=0;i<code-92;++i)best=min(best,D(read<B>(a+i*B)+read<B>(b+i*B)));
    }
    return best;
}
// The memory contract is 15 readable bytes beyond the last true column
// of a row. Padding may contain any bits. No spill into the next row.
template<V B,bool One=false>inline D score(const uint8_t* a,const uint8_t* b,V code){
#if defined(__SSE4_1__) && defined(__SSSE3__)
    auto load=[](const uint8_t* p){return _mm_loadu_si128(reinterpret_cast<const __m128i*>(p));};
    auto alpha=load(a),beta=load(b);
    if constexpr(One){
        if(!code){
            auto x=V(_mm_cvtsi128_si32(alpha)),y=V(_mm_cvtsi128_si32(beta));
            if constexpr(B==3)return (x&K)+(y&K);
            else return min(INF,x+y);
        }
    }
    __m128i v;
    if(code<Patterns::limit){
        auto& pair=shifts<B>.pair[code];
        auto x=_mm_shuffle_epi8(alpha,load(pair.a));
        auto y=_mm_shuffle_epi8(beta,load(pair.b));
        v=_mm_add_epi32(x,y);
    }else{
        auto unpack=[](__m128i x){
            if constexpr(B==3)return _mm_shuffle_epi8(x,_mm_setr_epi8(0,1,2,-1,3,4,5,-1,6,7,8,-1,9,10,11,-1));
            else return x;
        };
        v=_mm_add_epi32(unpack(alpha),unpack(beta));
        V width=code-92;
        for(V i=4;i<width;i+=4){
            V z=B*min(i,width-4);
            v=_mm_min_epu32(v,_mm_add_epi32(unpack(load(a+z)),unpack(load(b+z))));
        }
    }
    v=_mm_min_epu32(v,_mm_srli_si128(v,8));
    v=_mm_min_epu32(v,_mm_srli_si128(v,4));
    return min(INF,D(_mm_cvtsi128_si32(v)));
#else
    return scalar<B>(a,b,code);
#endif
}
} // namespace lab::window_codec
