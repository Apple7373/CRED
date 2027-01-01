#pragma once
#include "residence.hpp"
namespace lab::staging {
using U=uint64_t;
using Term=Transfer::Term;
using HeadItem=PackedTier::Item;
// Small occupancies are copied without a data-dependent branch. A queue
// slot is real only once it is included in the committed count.
struct alignas(64) Head{
    HeadItem small[3];
    const HeadItem* extra=nullptr;
    V n=0;
};
static_assert(sizeof(Head)==64);
using Mode=residence::Mode;
inline constexpr const char* names[]={"native","slab","three","first","all","ahead"};
struct Index:residence::Index{
    vector<Head> head;
    vector<D> dummy;
    struct Counts{U empty=0,overflow=0,candidates=0,committed=0,groups=0;} stats;
    Index(const Core& c,const FastMap& f,const residence::Plan& s,const vector<V>& ids,
          Mode m=Mode::slab,bool mirror=true)
        :residence::Index(c,f,s,ids,m){
        if(mirror){
            head.resize(s.shape.size());V tail=0;
            for(auto v:s.shape)tail=max(tail,v.tail);
            dummy.resize(max(1u,tail));
            for(V z=1;z<head.size();++z)refresh(z);
        }
    }
    void refresh(V z){
        auto& h=head[z];auto& cell=tier[0].cell[z];
        h.n=cell.n;
        HeadItem idle{dummy.data(),0,0};
        for(V j=0;j<3;++j)h.small[j]=j<h.n?cell.item(1+j):idle;
        // The spill interval is permanently reserved. A pointer beyond
        // its end is never formed, including for a one-vertex component.
        h.extra=h.n>3?cell.more+2:nullptr;
    }
    void change(char op,V id){
        residence::Index::change(op,id);
        if(!head.empty())refresh(address[id].cell[0]);
    }
    size_t bytes()const{
        return sizeof(*this)-sizeof(residence::Index)+residence::Index::bytes()+
            head.capacity()*sizeof(Head)+dummy.capacity()*sizeof(D);
    }
    struct Request{HeadItem item;const Term* list;V n;};
    template<V N,V Style,bool Track,V B>
    bool near(V q,V k,Answer& out){
        static_assert(Style>=2&&Style<=5&&B>0);
        auto& a=address[q];auto& m=*maps.maps[0];V home=a.cell[0];
        auto& cell=m.cells[home];auto& row=maps.rows[0]->rows[home];
        auto src=m.arm.empty()?nullptr:m.arm.data()+a.arm[0];
        U offset=0,gate=INF;
        if(!cell.port.empty()){
            offset=U(a.shift)+*min_element(src,src+cell.port.size());
            gate=min<U>(INF,offset+row.stop);
        }
        using Key=KeyOrder<true>;
        alignas(64) U best[N];V count=0;
        bool ready=false;D upper=D(gate);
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
                V j=k-1;
                while(j&&best[j-1]>key){best[j]=best[j-1];--j;}
                best[j]=key;upper=Key::length(best[k-1]);
            }else{
                best[count++]=key;
                if(count==N)reduce();
            }
        };
        auto& local=tier[0].cell[home];
        if constexpr(Track){++log.reads;log.live+=local.n;log.local+=local.n;}
        for(V j=1;j<=local.n;++j){
            auto& z=local.item(j);put(z.id,inside(0,q,src,z));
        }
        // A full block is processed now or one block later. Its final
        // triple can extend at most two positions beyond B.
        constexpr bool ahead=Style==5;
        alignas(64) Request jobs[ahead?2:1][B+2];
        V which=0,used=0,later=0;
        auto warm=[](const Request& q){__builtin_prefetch(q.item.vec+q.list->b,0,2);};
        auto eval=[&](const Request* rows,V length){
            if constexpr(Track){++stats.groups;stats.committed+=length;}
            for(V j=0;j<length;++j){
                auto p=rows[j];U score=INF;auto z=p.item;
                for(V u=0;u<p.n;++u){
                    auto r=p.list[u];
                    score=min(score,U(src[r.a])+r.d+z.vec[r.b]);
                }
                if constexpr(Track){
                    ++log.visits;log.terms+=p.n;
                    log.resident+=z.vec!=m.arm.data()+address[z.id].arm[0];
                }
                put(z.id,score+a.shift+z.shift);
            }
        };
        auto flush=[&](){
            if constexpr(ahead){
                for(V i=0;i<used;++i)warm(jobs[which][i]);
                if(later)eval(jobs[which^1],later);
                which^=1;later=used;
            }else eval(jobs[0],used);
            used=0;
        };
        if(!cell.port.empty()){
            V prev=0;
            for(size_t i=0;i<row.targets.size();++i){
                auto e=row.targets[i];
                U lower=offset+e.floor;if(lower>upper)break;
                if(i+6<row.targets.size())__builtin_prefetch(&head[row.targets[i+6].cell],0,2);
                auto& h=head[e.cell];V num=e.end-prev;
                if constexpr(Track){
                    ++log.reads;log.live+=h.n;
                    stats.empty+=!h.n;stats.overflow+=h.n>3;stats.candidates+=h.n;
                }
                if(!num)continue;
                auto seq=row.pairs.data()+prev;prev=e.end;
                auto offer=[&](const HeadItem& z){
                    if(lower+z.shift>upper)return;
                    auto& r=jobs[which][used++];r={z,seq,num};
                    if constexpr(!ahead)warm(r);
                    if(used>=B)flush();
                };
                if constexpr(Style==2){
                    for(V u=0;u<min(3u,h.n);++u)offer(h.small[u]);
                }else{
                    Request* p=jobs[which]+used;
                    for(V u=0;u<3;++u)p[u]={h.small[u],seq,num};
                    if constexpr(Style==3)warm(p[0]);
                    if constexpr(Style==4)for(V u=0;u<3;++u)warm(p[u]);
                    used+=min(3u,h.n);
                    if(used>=B)flush();
                }
                for(V u=3;u<h.n;++u)offer(h.extra[u-3]);
            }
            if constexpr(ahead){
                if(used)for(V i=0;i<used;++i)warm(jobs[which][i]);
                if(later)eval(jobs[which^1],later);
            }
            if(used)eval(jobs[which],used);
        }
        if(count<k&&gate<INF)return false;
        if(!ready)reduce();
        out.reserve(count);
        for(V i=0;i<count;++i)out.emplace_back(Key::length(best[i]),Key::id(best[i]));
        return true;
    }
    template<V Style,bool Track=false>Answer query(V q,V k){
        if constexpr(Style<=1)return residence::Index::ask<Track>(q,k);
        else{
            if(!q||q>=address.size()||!k||head.empty())throw invalid_argument("staged query");
            if(!posts)return {};
            Answer out;
            bool ok=k<=12?near<16,Style,Track,8>(q,k,out):
                    k<=32?near<32,Style,Track,16>(q,k,out):
                    k<=64&&near<64,Style,Track,16>(q,k,out);
            if(ok)return out;
            if constexpr(Track)++log.wide;
            return inverse.finish<Track>(*this,q,k,frontier::Method::inverse,out);
        }
    }
};
} // namespace lab::staging
