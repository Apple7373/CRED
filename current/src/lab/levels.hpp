#pragma once
#include "refinement.hpp"
#include "portal_index.hpp"
namespace lab {
// Each level may use a different vertex order. Only the peeled Core and
// its vertex numbering must coincide. Level zero owns the full-range map.
struct Levels {
    using Member=Refinement::Member;
    const Core& c;
    vector<const Factor*> rows;
    const FarMap& far;
    struct Stats{
        array<uint64_t,4> chosen{};
        uint64_t retries=0,far_queries=0,regions=0,candidates=0,terms=0;
    };
    static vector<const PortalMap*> maps(const vector<const Factor*>& f,bool external=false){
        vector<const PortalMap*> v;
        for(auto r:f){
            check((external||!r->symbolic_bytes)&&!r->guarded,"levels require real factors and a column provider");
            v.push_back(&r->map);
        }
        return v;
    }
    Refinement sets;
    vector<uint64_t> heap;
    vector<D> dist;
    vector<V> touched;
    size_t posts;
    Levels(const Core& c,vector<const Factor*> layers,const FarMap& far,const vector<V>& objects,bool external=false):
        c(c),rows(move(layers)),far(far),sets(c,maps(rows,external),objects),
        dist(far.in.size(),INF),posts(sets.live){
        check(rows[0]->map.cells.size()==far.out.size(),"incorrect map for fallback");
    }
    void validate(V v)const{if(!v || v>=c.id.size())throw out_of_range("invalid vertex id");}
    void change(char op,V v){validate(v);sets.change(op,v);posts=sets.live;}
    V choose(V k)const{
        for(V j=rows.size()-1;j>0;j--){
            auto& r=*rows[j];
            if(double(sets.live)*r.cap>=3.*k*(r.map.cells.size()-1))return j;
        }
        return 0;
    }
    D tree(V a,V b)const{
        D both=c.offset[a]+c.offset[b];
        while(a!=b){if(c.offset[a]>c.offset[b])a=c.par[a];else b=c.par[b];}
        return both-2*c.offset[a];
    }
    template<bool Track=false> Answer ask(V q,V k,Stats* stats=nullptr,V force=UINT32_MAX){
        return lookup<Track,void>(q,k,stats,force,nullptr);
    }
    template<bool Track,class Provider,bool Early=false> Answer lookup(V q,V k,Stats* stats,V force,Provider* provider){
        validate(q);if(!k)throw invalid_argument("positive k required");
        V start=force==UINT32_MAX?choose(k):force;
        if(start>=rows.size())throw invalid_argument("invalid layer");
        if constexpr(Track)++stats->chosen[min<V>(start,3)];
        D top=INF,shift=c.offset[q];V x=c.id[q];
        auto clip=[&](bool dedup){
            if(heap.size()<k)return;
            nth_element(heap.begin(),heap.begin()+k-1,heap.end());heap.resize(k);
            top=D(heap.back()>>32);
            if(dedup)for(V j=0;j<k;j++)sets.items[sets.where[V(heap[j])]].pos=j;
        };
        auto offer=[&](Member& s,uint64_t d,bool dedup){
            if(d>top||d>=INF)return;
            auto key=(d<<32)|s.id;
            if(dedup){
                if(s.pos<heap.size()&&V(heap[s.pos])==s.id){
                    heap[s.pos]=min(heap[s.pos],key);return;
                }
                s.pos=heap.size();
            }
            heap.push_back(key);
            if constexpr(Early){
                if(heap.size()==k)top=min(top,D(*max_element(heap.begin(),heap.end())>>32));
            }
            if(heap.size()>=2*size_t(k))clip(dedup);
        };
        for(V layer=start;;--layer){
            // Every term of a real column represents a walk. Even if a
            // trial cannot certify its list, a kth distinct feasible upper
            // bound remains safe at every other resolution.
            heap.clear();
            const auto& t=*rows[layer];const auto& m=t.map;
            const auto& v=m.node[x];V b=v.cell;
            const auto& home=m.cells[b];const auto& row=t.rows[b];
            const D* arm=nullptr;
            if(!home.port.empty()){
                if constexpr(is_void_v<Provider>)arm=m.arm.data()+v.arm;
                else arm=provider->query(layer,x);
            }
            auto member=[&](Member& z)->const D*{
                if constexpr(!is_void_v<Provider>)return provider->member(layer,z,sets.where[z.id]);
#ifdef LAB_MASK_ONLY
                else return m.arm.data()+m.node[z.x].arm;
#else
                else return layer?m.arm.data()+m.node[z.x].arm:z.arm;
#endif
            };
            auto local=[&](){
                sets.visit(layer,b,[&](Member& z){
                    if constexpr(Track)++stats->candidates;
                    uint64_t d;
                    if(z.x==x)d=tree(q,z.id);
                    else if constexpr(is_void_v<Provider>)d=uint64_t(shift)+m.same(x,z.x)+z.shift;
                    else d=uint64_t(shift)+provider->same(layer,x,z.x,arm,home.port.empty()?nullptr:member(z))+z.shift;
                    offer(z,d,false);
                });
            };
            local();if(home.port.empty())break;
            uint64_t root=uint64_t(shift)+*min_element(arm,arm+home.port.size());
            V begin=0;
            for(auto e:row.targets){
                if(root+e.floor>top)break;
                if constexpr(Track)++stats->regions;
                sets.visit(layer,e.cell,[&](Member& z){
                    if(root+e.floor+z.shift>top)return;
                    const D* other=member(z);
                    uint64_t best=INF;
                    if constexpr(Track){++stats->candidates;stats->terms+=e.end-begin;}
                    for(V j=begin;j<e.end;j++){
                        auto p=row.pairs[j];best=min(best,uint64_t(arm[p.a])+p.d+other[p.b]);
                    }
                    offer(z,best+shift+z.shift,false);
                });
                begin=e.end;
            }
            if(row.stop==INF)break;
            if(heap.size()>=k && top>=root+row.stop)clip(false);
            if(heap.size()>=k && top<root+row.stop)break;
            if(layer){if constexpr(Track)++stats->retries;continue;}
            if constexpr(Track)++stats->far_queries;
            heap.clear();local();
            const auto& plan=far.plans[b];
            bool direct=sets.live*5<far.out.size();
            for(auto e:far.out[b]){
                if(root+e.base>top)break;
                uint64_t d=uint64_t(shift)+e.base+plan.apply(e.idx,arm);
                if(d>top||d>=INF)continue;
                if(direct){dist[e.other]=D(d);touched.push_back(e.other);continue;}
                for(auto u:far.in[e.other]){
                    if(d+u.base>top)break;
                    if(u.other==b)continue;
                    sets.visit(0,u.other,[&](Member& z){
                        if(d+u.base+z.shift>top)return;
                        auto v=far.plans[u.other].apply(u.idx,member(z));
                        offer(z,d+u.base+v+z.shift,true);
                    });
                }
            }
            if(direct){
                for(V dst=1;dst<far.out.size();dst++)if(dst!=b)sets.visit(0,dst,[&](Member& z){
                    D best=INF;const auto* a=member(z);
                    for(auto e:far.out[dst]){
                        if(uint64_t(e.base)+z.shift>min(top,best))break;
                        auto d=uint64_t(dist[e.other])+e.base+z.shift;
                        if(d>top||d>=best)continue;
                        best=min<uint64_t>(best,d+far.plans[dst].apply(e.idx,a));
                    }
                    offer(z,best,false);
                });
                for(V v:touched)dist[v]=INF;
                touched.clear();
            }
            break;
        }
        if(heap.size()>k){nth_element(heap.begin(),heap.begin()+k,heap.end());heap.resize(k);}
        sort(heap.begin(),heap.end());Answer out;out.reserve(heap.size());
        for(auto z:heap)out.emplace_back(D(z>>32),V(z));return out;
    }
    size_t bytes()const{
        size_t b=sizeof(*this)+sets.bytes()-sizeof(sets)+rows.capacity()*sizeof(const Factor*)+
            far.bytes()+heap.capacity()*8+(dist.capacity()+touched.capacity()+c.id.capacity()+
            c.offset.capacity()+c.par.capacity()+c.root.capacity())*4;
        for(auto r:rows)b+=r->map.bytes()+r->bytes();
        return b;
    }
};
struct LevelMaps{
    vector<unique_ptr<PortalMap>> maps;
    vector<unique_ptr<Factor>> factors;
    unique_ptr<FarMap> far;
    vector<const Factor*> refs;
    LevelMaps(const Hierarchy& h,const Graph& g,V s=1024,V cap=192,int threads=1){
        check(s>0 && threads>=1 && threads<=64,"bad level parameters");
        for(auto [width,cnt]:array<pair<V,V>,3>{{{s,cap},{max(1u,s/4),min(cap,80u)},{max(1u,s/16),min(cap,48u)}}}){
            if(!maps.empty() && width==1 && maps.back()->cells.size()==g.size())break;
            auto& m=maps.emplace_back(make_unique<PortalMap>(h,g,width));
            if(!far)far=make_unique<FarMap>(h,*m);
            factors.emplace_back(make_unique<Factor>(*m,cnt,threads));refs.push_back(factors.back().get());
            if(width==1)break;
        }
    }
};
} // namespace lab
