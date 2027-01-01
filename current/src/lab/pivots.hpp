#pragma once
#include "bellman_gate.hpp"
namespace lab::pivots {
using U=uint64_t;
using B=first_bad::Builder;
struct Log {
    U rows=0,sites=0,edge_tests=0,internal=0,external=0,active=0,projected=0,duplicates=0,covered=0,aligned=0;
    U resolved=0,offered=0,selected=0,by_guard=0,by_count=0,unbounded=0,empty=0,max_list=0;
    double index=0,errors=0,plan=0;
};
struct Directory {
    // Each hit holds (path length, original ID of a core vertex). The
    // core→original map can be discarded immediately after compiling.
    struct Row{V start=0;D end=INF;};
    vector<Row> begin;
    vector<Hit> list;
    span<const Hit> keys(V x)const{
        return span<const Hit>(list).subspan(begin[x].start,begin[x+1].start-begin[x].start);
    }
    D gate(V x,V budget=UINT32_MAX)const{
        auto part=keys(x);return part.size()<=budget?begin[x].end:part[budget].first;
    }
    size_t bytes()const{return sizeof(*this)+sizeof(Row)*begin.capacity()+sizeof(Hit)*list.capacity();}
    Directory prefix(V n)const{
        Directory d;d.begin.resize(begin.size());
        for(V x=1;x+1<begin.size();++x){
            auto z=keys(x);d.begin[x]={PortalMap::limit(d.list.size()),gate(x,n)};
            d.list.insert(d.list.end(),z.begin(),z.begin()+min<size_t>(n,z.size()));
        }
        d.begin.back().start=PortalMap::limit(d.list.size());d.list.shrink_to_fit();return d;
    }
};
struct Solver {
    struct Route {V other;B::Block block;};
    struct Profile {V site;vector<Hit> faults;};
    struct Cursor{
        D dist,add;
        const Hit* current;
        const Hit* last;
        bool operator>(const Cursor& b)const{
            return dist!=b.dist?dist>b.dist:current->second>b.current->second;
        }
    };
    const Core& c;
    const Factor& f;
    const PortalMap& m;
    B scratch;
    vector<vector<Profile>> profiles;
    vector<vector<Route>> search;
    vector<D> boundary;
    vector<V> seen,touched;
    vector<Cursor> queue;
    vector<D> tmp;
    vector<Hit> pick;
    Log log;
    Solver(const Core& src,const Factor& table)
        :c(src),f(table),m(table.map),scratch(c.g,f),profiles(m.cells.size()),search(m.cells.size()),
         boundary(m.node.size(),INF),seen(m.node.size()){
        check(c.orig.size()==m.node.size(),"compile before releasing original IDs");
        log.index=scratch.stats.compile;
        double t=now();
        for(V b=1;b<m.cells.size();++b){
            V from=0;
            for(auto e:f.rows[b].targets){
                search[b].push_back({e.cell,{from,e.end,true}});from=e.end;
            }
            sort(search[b].begin(),search[b].end(),[](auto a,auto b){return a.other<b.other;});
        }
        log.index+=now()-t;t=now();
        for(V b=1;b<m.cells.size();++b)alerts(b);
        log.errors=now()-t;
    }
    // All violating crossing endpoints at the rim must be retained here.
    // An endpoint outside the table may later be a useful new origin.
    void alerts(V b){
        auto& w=scratch;auto& row=f.rows[b];
        w.group.clear();w.group.push_back(b);w.selected[b].active=true;
        for(auto r:search[b]){w.group.push_back(r.other);w.selected[r.other]=r.block;}
        w.arcs.clear();
        for(V d:w.group)for(auto q:w.areas[d].leaving)if(m.node[q.v].cell!=b)w.arcs.push_back(q);
        for(V x:w.areas[b].origins){
            auto& z=profiles[b].emplace_back(Profile{x,{}});++log.sites;
            for(V y:w.areas[b].contacts)w.estimate[y]=m.same(x,y);
            for(auto r:search[b])for(V y:w.areas[r.other].contacts)
                w.estimate[y]=B::score(w.data(x),w.data(y),row,r.block);
            touched.clear();
            for(auto a:w.arcs){
                D price=w.estimate[a.u]+a.w;
                if(price<w.incoming[a.v]){
                    if(w.incoming[a.v]==INF)touched.push_back(a.v);
                    w.incoming[a.v]=price;
                }
            }
            log.edge_tests+=w.arcs.size();
            for(V y:touched){
                D v=w.incoming[y];w.incoming[y]=INF;
                if(!w.selected[m.node[y].cell].active){z.faults.emplace_back(v,y);++log.external;}
                else if(v<w.estimate[y]){z.faults.emplace_back(v,y);++log.internal;}
            }
            sort(z.faults.begin(),z.faults.end());
            if(!z.faults.empty()){boundary[x]=z.faults[0].first;++log.active;}
            log.max_list=max<U>(log.max_list,z.faults.size());
        }
        for(V d:w.group)w.selected[d].active=false;
    }
    // x and y are crossing endpoints. This is used only when the
    // candidate residual is strictly inside x's own proven radius.
    D near(V x,V y)const{
        V b=m.node[x].cell,t=m.node[y].cell;
        if(t==b)return m.same(x,y);
        auto& z=search[b];auto it=lower_bound(z.begin(),z.end(),t,[](auto a,V key){return a.other<key;});
        if(it==z.end()||it->other!=t)return INF;
        return B::score(scratch.data(x),scratch.data(y),f.rows[b],it->block);
    }
    // Merge all projected violation streams. The first occurrence of y
    // realizes the best relaxation of its original score, if one exists.
    D prescribe(V x,V budget){
        V b=m.node[x].cell;auto& w=scratch;
        pick.clear();queue.clear();++log.rows;
        auto& sets=profiles[b];
        if(sets.empty()){++log.unbounded;++log.empty;return INF;}
        auto& node=m.node[x];
        const D* a=f.expand(b,m.arm.data()+node.arm,tmp);
        auto add=[&](const Profile& p,D d){
            if(p.faults.empty())return;
            D z=d+p.faults.front().first;
            if(z<INF)queue.push_back({z,d,p.faults.data(),p.faults.data()+p.faults.size()});
        };
        auto self=find_if(sets.begin(),sets.end(),[&](const Profile& p){return p.site==x;});
        if(self!=sets.end())add(*self,0);
        else for(auto& p:sets)add(p,m.same(x,p.site));
        make_heap(queue.begin(),queue.end(),greater<Cursor>());
        D stop=INF,first=INF;bool limited=false;
        while(!queue.empty()&&queue.front().dist<stop){
            pop_heap(queue.begin(),queue.end(),greater<Cursor>());
            auto h=queue.back();V v=h.current->second;D t=h.dist;++log.projected;
            if(++h.current==h.last||(h.dist=h.add+h.current->first)>=INF)queue.pop_back();
            else{queue.back()=h;push_heap(queue.begin(),queue.end(),greater<Cursor>());}
            if(seen[v]==x){++log.duplicates;continue;}
            seen[v]=x;
            const auto& z=search[b];V dest=m.node[v].cell;
            auto it=lower_bound(z.begin(),z.end(),dest,[](auto q,V k){return q.other<k;});
            if(it!=z.end()&&it->other==dest){
                ++log.aligned;
                if(t>=B::score(a,w.data(v),f.rows[b],it->block)){++log.covered;continue;}
            }
            first=min(first,t);++log.offered;
            bool redundant=false;
            for(auto [u,y]:pick){
                if(t>u&&near(y,v)<=t-u){redundant=true;break;}
            }
            if(redundant){++log.resolved;continue;}
            if(pick.size()==budget){stop=t;limited=true;break;}
            pick.emplace_back(t,v);
            stop=min(stop,t+boundary[v]);
        }
        if(self!=sets.end())check(first==boundary[x],"loss of boundary radius");
        if(!pick.empty())check(stop>=pick.back().first,"decreasing certificates");
        else ++log.empty;
        if(stop==INF)++log.unbounded;
        else if(limited)++log.by_count;
        else ++log.by_guard;
        log.selected+=pick.size();
        return stop;
    }
    Directory run(V budget){
        check(!log.rows,"run this solver once");double t=now();
        Directory out;out.begin.resize(m.node.size()+1);
        for(V x=1;x<m.node.size();++x){
            V start=PortalMap::limit(out.list.size());
            D cut=prescribe(x,budget);
            out.begin[x]={start,cut};
            for(auto [s,v]:pick)out.list.emplace_back(s,c.orig[v]);
        }
        out.begin.back().start=PortalMap::limit(out.list.size());out.list.shrink_to_fit();
        log.plan=now()-t;
        check(log.by_count+log.by_guard+log.unbounded==log.rows,"missing cutoff reasons");
        return out;
    }
};
} // namespace lab::pivots
