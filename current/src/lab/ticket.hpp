#pragma once
#define LAB_LINEAGE
#define LAB_NORMAL_BATCH
#define LAB_RELAY
#define LAB_FRONTIER
#define LAB_RESIDENCE
#define LAB_DIRECT_STRIPE
#include "broad.hpp"
// A destination has three cached objects and a possible continuation.
// In a packed ticket, one set bit corresponds to one actual job.
namespace lab::ticket {
using U=uint64_t;
using List=vector<V>;
using Byte=uint8_t;
using Table=lab::big_window::Table;
using Entry=lab::broad::Entry;
using Base=lab::big_window::Reader<3>;
static_assert(sizeof(Entry)==8&&sizeof(V)==4);
constexpr V mark(V n){return (1u<<min(4u,n))-1u;}
inline V eight(const Entry* e,const V* a){
    V l=a[e[0].cell()]|a[e[1].cell()]<<4|a[e[2].cell()]<<8|a[e[3].cell()]<<12;
    V h=a[e[4].cell()]|a[e[5].cell()]<<4|a[e[6].cell()]<<8|a[e[7].cell()]<<12;
    return l|(h<<16);
}
inline V gather(const Entry* e,const V* a){
#if defined(__AVX2__) && !defined(TICKET_SCALAR)
    auto lo=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(e));
    auto hi=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(e+4));
    auto v=_mm256_castps_si256(_mm256_shuffle_ps(_mm256_castsi256_ps(lo),_mm256_castsi256_ps(hi),_MM_SHUFFLE(2,0,2,0)));
    v=_mm256_permute4x64_epi64(v,_MM_SHUFFLE(3,1,2,0));
    auto id=_mm256_and_si256(v,_mm256_set1_epi32(Entry::maxcell));
    auto x=_mm256_i32gather_epi32(reinterpret_cast<const int*>(a),id,4);
    auto y=_mm256_mullo_epi32(x,_mm256_setr_epi32(1,16,256,4096,65536,1<<20,1<<24,1<<28));
    auto z=_mm_or_si128(_mm256_castsi256_si128(y),_mm256_extracti128_si256(y,1));
    z=_mm_or_si128(z,_mm_srli_si128(z,8));z=_mm_or_si128(z,_mm_srli_si128(z,4));
    return V(_mm_cvtsi128_si32(z));
#else
    return eight(e,a);
#endif
}
template<V Block,bool Gather>inline U issue(const Entry* e,const V* a,V n){
    static_assert(Block==8||Block==16);
    auto full=[&](const Entry* p){return Gather?gather(p,a):eight(p,a);};
    if(n==Block){
        if constexpr(Block==8)return full(e);
        else return full(e)|(U(full(e+8))<<32);
    }
    U all=0;for(V j=0;j<n;++j)all|=U(a[e[j].cell()])<<(4*j);
    return all;
}
struct Marked:Base{
    List live;
    struct Log{U blocks=0,marks=0,small=0,spill=0,extra=0,packed=0;} signal;
    Marked(const Core& c,const Table& t,const List& ids):Base(c,t,ids),live(head.size()){
        for(V b=1;b<head.size();++b)live[b]=mark(head[b].n);
    }
    void change(char op,V v){
        Base::change(op,v);V b=address[v].cell[0];live[b]=mark(head[b].n);
    }
    size_t bytes()const{return Base::bytes()+sizeof(*this)-sizeof(Base)+live.capacity()*sizeof(V);}
    void verify()const{
        for(V b=1;b<head.size();++b)
            if(live[b]!=mark(head[b].n)||head[b].n!=tier[0].cell[b].n)throw logic_error("invalid activity code");
    }
};
template<V Block=8,bool Gather=false,V Ahead=6,V BatchSize=16,bool by_cell=false,bool eager=false>
struct Reader:Marked{
    using Marked::Marked;
    struct Job{const Byte* src;const Byte* dest;V id,shift,code;};
    template<V N,bool Track,V Batch>bool eval(V q,V k,Answer& out){
        auto& x=address[q];auto& map=*maps.maps[0];
        V home=x.cell[0],end=x.pos[1],roll=x.pos[2];U start=x.cell[1],gate=x.cell[2];
        auto local=map.arm.empty()?nullptr:map.arm.data()+x.arm[0];
        auto src=reinterpret_cast<const Byte*>(source(x));
        auto links=end?layout.entries.data()+x.cell[3]:nullptr;
        for(V j=0;j<min(48u,end);j+=8)__builtin_prefetch(links+j,0,2);
        for(V j=0;j<min(80u,x.arm[3]);j+=16)__builtin_prefetch(src+4*j,0,2);
        if(local)__builtin_prefetch(local,0,2);
        auto pull=[&](const Entry& e){
            __builtin_prefetch(src+3*e.a(),0,2);__builtin_prefetch(head.data()+e.cell(),0,2);
        };
        if constexpr(Ahead)for(V j=0;j<min(Ahead,end);++j)pull(links[j]);
        using Key=KeyOrder<true>;
        alignas(64) U best[N];V count=0;D upper=D(gate);bool ready=false;
        auto reduce=[&](){
            fill(best+count,best+N,Key::invalid);Key::sort<N>(best);
            if(count>=k){count=k;upper=Key::length(best[k-1]);}
            ready=true;
        };
        auto put=[&](V id,U dist){
            if(dist>upper||dist>=gate)return;
            U key=Key::pack(dist,id);
            if(ready){
                if(key>=best[k-1])return;
                V j=k-1;while(j&&best[j-1]>key){best[j]=best[j-1];--j;}
                best[j]=key;upper=Key::length(best[k-1]);
            }else{
                best[count++]=key;if(count==N)reduce();
            }
        };
        auto& cell=tier[0].cell[home];
        if constexpr(Track){++log.reads;log.live+=cell.n;log.local+=cell.n;}
        for(V j=1;j<=cell.n;++j){
            auto& it=cell.item(j);put(it.id,inside(0,q,local,it));
        }
        alignas(64) Job jobs[Batch+2];V used=0;
        auto consume=[&](){
            if constexpr(Track){++stats.groups;stats.committed+=used;}
            for(V j=0;j<used;++j){
                auto& it=jobs[j];
                auto raw=window_codec::score<3>(it.src,it.dest,it.code);
                if constexpr(Track){++log.visits;log.terms+=window_codec::length(it.code);}
                put(it.id,U(raw)+x.shift+it.shift);
            }
            used=0;
        };
        auto offer=[&](V j,const Entry& e,const Item& z){
            auto dest=reinterpret_cast<const Byte*>(z.vec)+3*e.b();
            jobs[j]={src+3*e.a(),dest,z.id,z.shift,e.code()};
            __builtin_prefetch(dest,0,2);
        };
        auto extra=[&](const Entry& e,U lower){
            auto& h=head[e.cell()];
            if constexpr(Track)++signal.spill;
            for(V j=3;j<h.n;++j){
                auto& z=h.extra[j-3];if(lower+z.shift>upper)continue;
                if constexpr(Track)++signal.extra;
                offer(used++,e,z);if(used>=Batch)consume();
            }
        };
        for(V first=0;first<end;first+=Block){
            auto p=links+first;
            if(start+(U(p[0].floor())<<roll)>upper)break;
            V n=min(Block,end-first);
            auto word=issue<Block,Gather>(p,live.data(),n);
            if constexpr(Track){++signal.blocks;signal.marks+=n;signal.packed+=popcount(word);}
            if constexpr(Ahead){
                if(first+Ahead<end)for(V j=first+Ahead;j<min(first+Ahead+n,end);++j)pull(links[j]);
            }else if constexpr(eager){
                for(U h=word&0x1111111111111111ull;h;h&=h-1)pull(p[countr_zero(h)>>2]);
            }
            if constexpr(by_cell)word&=0x1111111111111111ull;
            while(word){
                V j=countr_zero(word);word&=word-1;
                auto& e=p[j>>2];U lower=start+(U(e.floor())<<roll);
                if(lower>upper)goto finish;
                auto& h=head[e.cell()];
                if constexpr(Track)if(!(j&3)){++log.reads;log.live+=h.n;}
                if constexpr(by_cell){
                    for(V z=0;z<3;++z)offer(used+z,e,h.small[z]);
                    used+=min(h.n,3u);
                    if constexpr(Track)signal.small+=min(h.n,3u);
                    if(used>=Batch)consume();
                    if(h.n>3)extra(e,lower);
                }else if((j&3)!=3){
                    offer(used++,e,h.small[j&3]);
                    if constexpr(Track)++signal.small;
                    if(used>=Batch)consume();
                }else extra(e,lower);
            }
        }
        finish:
        if(used)consume();
        if(count<k&&gate<INF)return false;
        if(!ready)reduce();
        out.reserve(count);
        for(V i=0;i<count;++i)out.emplace_back(Key::length(best[i]),Key::id(best[i]));
        return true;
    }
    template<bool Track=false>Answer ask(V q,V k){
        if(!q||q>=address.size()||!k)throw invalid_argument("invalid query");
        if(!posts)return {};
        Answer out;
        bool ok=k<=12?eval<16,Track,8>(q,k,out):k<=32?eval<32,Track,BatchSize>(q,k,out):
            k<=64&&eval<64,Track,BatchSize>(q,k,out);
        if(ok)return out;
        if constexpr(Track)++log.wide;
        return inverse.finish<Track>(*this,q,k,frontier::Method::inverse,out);
    }
};
} // namespace lab::ticket
