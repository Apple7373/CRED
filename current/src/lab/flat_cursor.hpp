#pragma once
#include "staging.hpp"
// A single-layer descriptor fits in the slots left unused by the larger
// four-layer service. No additional pointer is needed to read its bounds.
namespace lab::flat_cursor {
using U=uint64_t;
using Term=Transfer::Term;
using Row=Transfer::Row;
enum Mode:V{staged,gate_only,flat,hint,touch,start};
inline constexpr const char* names[]={"staged","gate","flat","hint","touch","start"};
struct Program{
    struct Point{D offset,stop;};
    struct Space{V first,size,pos,count;};
    struct Entry{D floor;uint16_t cell;uint8_t n,warm;};
    static_assert(sizeof(Entry)==8);
    vector<Point> point;
    vector<Space> blocks;
    vector<Entry> links;
    vector<Term> terms;
    bool valid=true;
    V max_id=0,max_terms=0,max_b=0;
    U clipped=0;
    double gate_s=0,layout_s=0;
    static bool fits(V cell,V width){return cell<=UINT16_MAX&&width<=UINT8_MAX;}
    Program(const LiftMaps& s,bool force=false){
        auto tick=now();
        check(s.maps.size()==1,"expected a single layer");
        auto& m=*s.maps[0];auto& f=*s.rows[0];
        point.resize(m.node.size());
        for(V x=1;x<m.node.size();++x){
            auto v=m.node[x];auto& d=point[x];V n=m.cells[v.cell].port.size();
            d.offset=n?*min_element(m.arm.data()+v.arm,m.arm.data()+v.arm+n):0;
            d.stop=min(INF,d.offset+f.rows[v.cell].stop);
        }
        gate_s=now()-tick;tick=now();
        U count=0,size=0;
        for(V c=1;c<f.rows.size();++c){
            auto& r=f.rows[c];V prev=0;
            for(auto e:r.targets){
                check(e.end>=prev&&e.end<=r.pairs.size(),"invalid term range");
                auto n=e.end-prev;max_id=max(max_id,e.cell);max_terms=max(max_terms,n);
                if(n){V b=r.pairs[prev].b;clipped+=b>255;max_b=max(max_b,b);}
                prev=e.end;
            }
            count+=r.targets.size();size+=r.pairs.size();
        }
        valid=!force&&fits(max_id,max_terms)&&count<UINT32_MAX&&size<UINT32_MAX;
        if(valid){
            links.reserve(count);terms.reserve(size);blocks.resize(f.rows.size());
            for(V c=1;c<f.rows.size();++c){
                auto& r=f.rows[c];
                blocks[c]={V(links.size()),V(r.targets.size()),V(terms.size()),V(r.pairs.size())};
                V prev=0;
                for(auto e:r.targets){
                    V n=e.end-prev;
                    V b=n?r.pairs[prev].b:0;
                    links.push_back({e.floor,uint16_t(e.cell),uint8_t(n),uint8_t(min(255u,b))});
                    prev=e.end;
                }
                terms.insert(terms.end(),r.pairs.begin(),r.pairs.end());
            }
        }
        layout_s=now()-tick;
    }
    size_t bytes(V id)const{
        if(!id)return 0;
        size_t z=sizeof(*this)+point.capacity()*sizeof(Point);
        if(id>gate_only)z+=blocks.capacity()*sizeof(Space)+links.capacity()*sizeof(Entry)+terms.capacity()*sizeof(Term);
        return z;
    }
    double time(V id)const{return !id?0:id==gate_only?gate_s:gate_s+layout_s;}
};
struct Index:staging::Index{
    const Program& program;
    V policy;
    Index(const Core& c,const FastMap& f,const residence::Plan& shape,const Program& p,
          const vector<V>& live,V id):staging::Index(c,f,shape,live),program(p),policy(id){
        check(policy<=start,"unknown flat reader");
        if(!id)return;
        if(!p.valid)policy=gate_only;
        static_assert(sizeof(Address)==64);
        for(V x=1;x<address.size();++x){
            auto& a=address[x];auto w=p.point[a.x];
            a.cell[1]=w.offset+a.shift;a.cell[2]=min(INF,w.stop+a.shift);
            if(policy>gate_only){
                auto b=p.blocks[a.cell[0]];
                a.cell[3]=b.first;a.arm[1]=b.size;a.arm[2]=b.pos;a.arm[3]=b.count;
            }
        }
    }
    size_t bytes()const{
        return staging::Index::bytes()+(policy?sizeof(*this)-sizeof(staging::Index)+program.bytes(policy):0);
    }
    template<V N,bool Track,V B,V Method>bool evaluate(V q,V k,Answer& out){
        static_assert(B&&Method>staged&&Method<=start);
        auto& a=address[q];auto& m=*maps.maps[0];V home=a.cell[0];
        auto src=m.arm.empty()?nullptr:m.arm.data()+a.arm[0];
        U offset=a.cell[1],gate=a.cell[2];
        const Term* terms=nullptr;
        const Program::Entry* slim=nullptr;
        const Transfer::Entry* expanded=nullptr;
        V length=0;
        if constexpr(Method==gate_only){
            const auto& row=maps.rows[0]->rows[home];
            length=row.targets.size();terms=row.pairs.data();expanded=row.targets.data();
        }else{
            length=a.arm[1];
            if(length)slim=program.links.data()+a.cell[3];
            if(a.arm[3])terms=program.terms.data()+a.arm[2];
            if constexpr(Method==start){
                for(V i=0;i<min(40u,length);i+=8)__builtin_prefetch(slim+i,0,2);
                for(V i=0;i<min(64u,a.arm[3]);i+=8)__builtin_prefetch(terms+i,0,2);
                if(src)__builtin_prefetch(src,0,2);
            }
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
        alignas(64) Request jobs[B+2];
        V used=0;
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
            eval(jobs,used);
            used=0;
        };
        if(length){
            V prev=0;
            for(V i=0;i<length;++i){
                V dest,num,b=0;D low;
                if constexpr(Method==gate_only){
                    auto e=expanded[i];
                    low=e.floor;dest=e.cell;num=e.end-prev;
                }else{
                    auto e=slim[i];
                    low=e.floor;dest=e.cell;num=e.n;b=e.warm;
                }
                U lower=offset+low;if(lower>upper)break;
                if(i+6<length){
                    V follow=Method==gate_only?expanded[i+6].cell:slim[i+6].cell;
                    __builtin_prefetch(&head[follow],0,2);
                }
                auto& h=head[dest];
                if constexpr(Track){
                    ++log.reads;log.live+=h.n;
                    stats.empty+=!h.n;stats.overflow+=h.n>3;stats.candidates+=h.n;
                }
                if(!num)continue;
                auto seq=terms+prev;prev+=num;
                if constexpr(Method>=touch)__builtin_prefetch(seq,0,2);
                if constexpr(Method<hint)b=seq->b;
                auto warm=[&](const Request& r){__builtin_prefetch(r.item.vec+b,0,2);};
                auto offer=[&](const Item& z){
                    if(lower+z.shift>upper)return;
                    auto& r=jobs[used++];r={z,seq,num};
                    warm(r);
                    if(used>=B)flush();
                };
                {
                    Request* p=jobs+used;
                    for(V u=0;u<3;++u)p[u]={h.small[u],seq,num};
                    for(V u=0;u<3;++u)warm(p[u]);
                    used+=min(3u,h.n);
                    if(used>=B)flush();
                }
                for(V u=3;u<h.n;++u)offer(h.extra[u-3]);
            }
            if(used)eval(jobs,used);
        }
        if(count<k&&gate<INF)return false;
        if(!ready)reduce();
        out.reserve(count);
        for(V i=0;i<count;++i)out.emplace_back(Key::length(best[i]),Key::id(best[i]));
        return true;
    }
    template<V Method,bool Track=false>Answer search(V q,V k){
        if constexpr(!Method)return staging::Index::query<4,Track>(q,k);
        else{
            if(!q||q>=address.size()||!k)throw invalid_argument("invalid query");
            if(!posts)return {};
            if constexpr(Method>gate_only)if(!program.valid)return search<gate_only,Track>(q,k);
            if constexpr(Track)check(policy==Method,"different installed program");
            Answer out;
            bool ok=k<=12?evaluate<16,Track,8,Method>(q,k,out):
                    k<=32?evaluate<32,Track,16,Method>(q,k,out):
                    k<=64&&evaluate<64,Track,16,Method>(q,k,out);
            if(ok)return out;
            if constexpr(Track)++log.wide;
            return inverse.finish<Track>(*this,q,k,frontier::Method::inverse,out);
        }
    }
};
} // namespace lab::flat_cursor
