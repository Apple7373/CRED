#pragma once
// Optimal prefix of corrections confined to the terminal's own region.
// Compile a second wave of true improvements, including any number of
// intervening omitted regions. The RAM-resident directory uses 8 B/entry.
#include "pivots.hpp"
namespace lab::entries {
using U=uint64_t;
using pivots::Directory;
struct Extension {
    U terminals=0,local=0,raw=0,unique=0,taken=0,injected=0,offcell=0;
    double bridge_s=0;
};
struct Solver: pivots::Solver {
    // slot[v] is a global contact number, pos[v] local to its own area.
    struct Portal {vector<Hit> arcs;vector<D> local;};
    vector<V> slot,pos,heads,previous;
    vector<Portal> bridge;
    Extension extra;
    Solver(const Core& c,const Factor& f,bool prune=true)
        :pivots::Solver(c,f),slot(m.node.size(),UINT32_MAX),pos(m.node.size()),
         heads(m.cells.size(),UINT32_MAX){
        auto start=now();
        for(V b=1;b<m.cells.size();++b){
            V i=0;
            for(V v:scratch.areas[b].contacts){
                pos[v]=i++;slot[v]=V(bridge.size());bridge.emplace_back();
            }
        }
        extra.terminals=bridge.size();
        for(V b=1;b<m.cells.size();++b){
            auto& group=scratch.areas[b].contacts;
            for(V v:group){
                auto& a=bridge[slot[v]].local;
                a.reserve(group.size());
                for(V w:group)a.push_back(m.same(v,w));
                extra.local+=group.size();
            }
        }
        vector<D> price(m.node.size(),INF);
        vector<Hit> pairs;
        for(V b=1;b<m.cells.size();++b){
            auto& area=scratch.areas[b];
            for(V v:area.contacts){
                auto& z=bridge[slot[v]];
                touched.clear();
                for(auto e:area.leaving){
                    ++extra.raw;
                    D d=z.local[pos[e.u]]+e.w;
                    if(d<price[e.v]){
                        if(price[e.v]==INF)touched.push_back(e.v);
                        price[e.v]=d;
                    }
                }
                pairs.clear();
                for(V y:touched){pairs.emplace_back(price[y],y);price[y]=INF;}
                sort(pairs.begin(),pairs.end());
                extra.unique+=pairs.size();
                // Any earlier exit reaching the same cell no later can
                // stand in for this one, even if the route leaves again.
                for(auto [s,w]:pairs){
                    V a=m.node[w].cell;bool drop=false;
                    if(prune)for(V j=heads[a];j!=UINT32_MAX;j=previous[j]){
                        auto [d,u]=z.arcs[j];
                        if(d+bridge[slot[u]].local[pos[w]]<=s){drop=true;break;}
                    }
                    if(drop)continue;
                    previous.push_back(heads[a]);heads[a]=V(z.arcs.size());
                    z.arcs.emplace_back(s,w);
                }
                extra.taken+=z.arcs.size();
                for(auto& h:z.arcs)heads[m.node[h.second].cell]=UINT32_MAX;
                previous.clear();
            }
        }
        extra.bridge_s=now()-start;
    }
    D solve(V x,V budget){
        V b=m.node[x].cell;auto& w=scratch;auto& sets=profiles[b];
        ++log.rows;pick.clear();previous.clear();queue.clear();
        if(sets.empty()){++log.unbounded;++log.empty;return INF;}
        auto& node=m.node[x];
        const D* a=f.expand(b,m.arm.data()+node.arm,tmp);
        auto add=[&](const vector<Hit>& stream,D d){
            if(stream.empty()||d+stream.front().first>=INF)return;
            queue.push_back({D(d+stream.front().first),d,stream.data(),stream.data()+stream.size()});
        };
        auto self=find_if(sets.begin(),sets.end(),[&](auto& p){return p.site==x;});
        if(self!=sets.end())add(self->faults,0);
        else for(auto& p:sets)add(p.faults,m.same(x,p.site));
        make_heap(queue.begin(),queue.end(),greater<Cursor>());
        D stop=INF,first=INF;
        while(!queue.empty()){
            pop_heap(queue.begin(),queue.end(),greater<Cursor>());
            auto h=queue.back();V v=h.current->second;D t=h.dist;++log.projected;
            if(++h.current==h.last||(h.dist=h.add+h.current->first)>=INF)queue.pop_back();
            else{queue.back()=h;push_heap(queue.begin(),queue.end(),greater<Cursor>());}
            if(seen[v]==x){++log.duplicates;continue;}
            seen[v]=x;
            V dest=m.node[v].cell;
            if(dest==b){++log.covered;++extra.offcell;continue;}
            const auto& z=search[b];
            auto it=lower_bound(z.begin(),z.end(),dest,[](auto q,V k){return q.other<k;});
            if(it!=z.end()&&it->other==dest){
                ++log.aligned;
                if(t>=pivots::B::score(a,w.data(v),f.rows[b],it->block)){++log.covered;continue;}
            }
            first=min(first,t);++log.offered;
            bool redundant=false;
            for(V j=heads[dest];j!=UINT32_MAX;j=previous[j]){
                auto [u,y]=pick[j];
                if(u+bridge[slot[y]].local[pos[v]]<=t){redundant=true;break;}
            }
            if(redundant){++log.resolved;continue;}
            if(pick.size()==budget){stop=t;break;}
            previous.push_back(heads[dest]);heads[dest]=V(pick.size());
            pick.emplace_back(t,v);
            auto n=queue.size();add(bridge[slot[v]].arcs,t);
            if(queue.size()>n){push_heap(queue.begin(),queue.end(),greater<Cursor>());++extra.injected;}
        }
        for(auto& h:pick)heads[m.node[h.second].cell]=UINT32_MAX;
        if(self!=sets.end())check(first==boundary[x],"first correction mismatch");
        if(!pick.empty())check(stop>=pick.back().first,"unsorted correction costs");
        else ++log.empty;
        if(stop==INF)++log.unbounded;else ++log.by_count;
        log.selected+=pick.size();
        return stop;
    }
    Directory run(V budget){
        check(!log.rows,"compiler already used");double t=now();
        Directory out;out.begin.resize(m.node.size()+1);
        if(U(m.node.size())*budget<UINT32_MAX)out.list.reserve(size_t(m.node.size()-1)*budget);
        for(V x=1;x<m.node.size();++x){
            V start=PortalMap::limit(out.list.size());
            D cut=solve(x,budget);
            out.begin[x]={start,cut};
            for(auto [s,v]:pick)out.list.emplace_back(s,c.orig[v]);
        }
        out.begin.back().start=PortalMap::limit(out.list.size());out.list.shrink_to_fit();
        log.plan=now()-t;
        check(log.by_count+log.unbounded==log.rows&&log.by_count+log.selected+log.resolved==log.offered,"missing reasons");
        return out;
    }
};
} // namespace lab::entries
