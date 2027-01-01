#pragma once
// Generate every indispensable actual endpoint pair for a requested
// closed neighborhood. No area-by-area all-pairs distance matrices.
#include "amend.hpp"
#include "quantile_gate.hpp"
namespace lab::obligations {
using U=uint64_t;
using J=int64_t;
using amend::Term;
using amend::Plan;
struct Map:LiftMaps {
    Map(const Hierarchy& h,const Graph& g,V width):LiftMaps(ArchiveLoad{}){
        lift.resize(1);
        auto& m=*maps.emplace_back(make_unique<PortalMap>(h,g,width));
        raw=original=m.arm.size();
        far=make_unique<FarMap>(h,m);
        auto& t=*rows.emplace_back(make_unique<Factor>(ArchiveLoad{},m,0));
        refs.push_back(&t);t.book.resize(m.cells.size());t.words=m.arm.size();
        t.symbolic_bytes=sizeof(t.book)+t.book.capacity()*sizeof(Factor::Plan);
        for(V b=1;b<t.rows.size();++b)if(!m.cells[b].port.empty())t.rows[b].stop=0;
    }
    void frozen(){
        auto& m=*maps.at(0);
        for(auto& z:m.cells)vector<D>().swap(z.metric);
        Graph().swap(m.overlay);
        vector<vector<PortalMap::Incidence>>().swap(m.rev);
    }
};
struct Rank {
    vector<D> threshold;
    gate::Metrics log;
    double seconds=0;
    Rank(const Core& c,const PortalMap& m,V H,V group=32):threshold(m.node.size(),INF){
        check(H&&group&&!m.overlay.empty(),"live overlay and positive coverage required");
        double start=now();
        auto tau=gate::Result::envelope(c,m,H);
        volume::Slices s(c,m,group);
        gate::Boxes boxes(s);gate::Probe p(boxes,log);
        for(V b=1;b<m.cells.size();++b){
            auto& f=m.cells[b].port;
            for(V x:s.contact[b]){
                ++log.contacts;
                D upper=INF;
                auto q=m.arm.data()+m.node[x].arm;
                for(V i=0;i<f.size();++i)upper=min(upper,q[i]+tau[f[i]]);
                threshold[x]=p.select(x,H,0,upper);
            }
        }
        seconds=now()-start;
    }
};
struct Basis:amend::Solver {
    vector<vector<Hit>> first;
    U initial_arcs=0,activated=0,checked=0,branches=0,skipped=0;
    Basis(const Core& c,const Factor& f,bool prune=true):amend::Solver(c,f,prune),first(bridge.size()){
        for(V i=1;i<f.rows.size();++i)check(f.rows[i].targets.empty(),"expected a blank base for demand planning");
        for(V u=1;u<c.g.size();++u)if(slot[u]!=UINT32_MAX){
            auto& v=first[slot[u]];
            for(auto e:c.g[u])if(m.node[u].cell!=m.node[e.v].cell){
                ++initial_arcs;v.emplace_back(e.w,e.v);
            }
            sort(v.begin(),v.end());
        }
    }
    Plan closed(V b,const vector<D>& h){
        check(h.size()==m.node.size(),"bad demand size");
        double start=now();Plan ans;
        q.clear();previous.clear();
        auto add=[&](V f,D offset,const vector<Hit>& s){
            if(s.empty())return;
            D p=offset+s.front().first;
            if(p>=INF||p>h[f])return;
            q.push_back({J(p)-h[f],p,offset,f,s.data(),s.data()+s.size()});
        };
        for(V a:scratch.areas[b].contacts)add(a,0,first[slot[a]]);
        activated+=q.size();
        make_heap(q.begin(),q.end(),greater<Event>());
        while(!q.empty()){
            pop_heap(q.begin(),q.end(),greater<Event>());
            auto e=q.back();
            V a=e.source,w=e.begin->second;D t=e.price;
            if(++e.begin==e.end||(e.price=e.offset+e.begin->first)>=INF||e.price>h[a])q.pop_back();
            else{e.key=J(e.price)-h[a];q.back()=e;push_heap(q.begin(),q.end(),greater<Event>());}
            ++checked;
            if(m.node[w].cell==b||hides<false>(ans.terms,a,w,t)){++skipped;continue;}
            accept(ans.terms,{a,w,t});
            auto n=q.size();add(a,t,bridge[slot[w]].arcs);
            if(q.size()!=n){push_heap(q.begin(),q.end(),greater<Event>());++branches;}
        }
        release(ans.terms);stats.route_s+=now()-start;stats.chosen+=ans.terms.size();
        // The closed construction does not calculate the first omitted key.
        // Keep 'next' as a conservative lower bound for omitted margins.
        ans.next=1;
        return ans;
    }
};
} // namespace lab::obligations
