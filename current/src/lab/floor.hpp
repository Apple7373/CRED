#pragma once
#include "factor.hpp"
namespace lab {
// Exact residuals without enumerating a Cartesian product of faces.
// Enumerate only inside contacts and owned upper anchors. Every old
// column and mu has a min-plus extension from this same set.
struct Floors {
    struct Profile{vector<D> delta,plain;};
    size_t points=0,positions=0,old_targets=0,old_terms=0,discarded=0,stronger=0,rejected=0;
    double seconds=0;
    void apply(Factor& t,const Graph& g){
        check(!t.guarded,"floors need walk witnesses");double start=now();
        auto& m=t.map;
        auto& rows=t.rows;
        vector<Profile> best(rows.size());
        old_targets+=t.targets;old_terms+=t.pairs;
        vector<D> tmp;
        for(V x=1;x<m.node.size();x++){
            auto& node=m.node[x];V b=node.cell;
            V n=m.cells[b].port.size();if(!n)continue;
            bool needed=!node.depth;
            for(auto e:g[x])if(m.node[e.v].cell!=b){needed=true;break;}
            if(!needed)continue;
            ++points;
            auto src=m.arm.data()+node.arm;
            auto a=t.symbolic_bytes?t.expand(b,src,tmp):src;
            V width=n;
            if(t.symbolic_bytes)width+=t.book[b].ends.size();
            else width=(x+1<m.node.size()?m.node[x+1].arm:V(m.arm.size()))-node.arm;
            if(width<n||width>65536)throw logic_error("unexpected dense row layout");
            auto& p=best[b];positions+=width;
            if(p.delta.empty()){p.delta.assign(width,INF);p.plain.assign(width,INF);}
            if(p.delta.size()!=width)throw logic_error("inconsistent direction count");
            D mu=*min_element(a,a+n);
            for(V j=0;j<width;j++){
                if(a[j]<mu)throw logic_error("non-walk direction");
                p.delta[j]=min(p.delta[j],a[j]-mu);
                p.plain[j]=min(p.plain[j],a[j]);
            }
        }
        t.targets=t.pairs=0;
        struct Block{D floor;V id,from,to;};
        vector<Transfer::Term> kept;
        vector<Block> block;
        for(V b=1;b<rows.size();b++){
            auto& row=rows[b];auto& p=best[b];
            V first=0;block.clear();kept.clear();
            for(auto e:row.targets){
                auto& q=best[e.cell];D floor=row.stop;
                V prev=kept.size();
                for(V i=first;i<e.end;i++){
                    auto u=row.pairs[i];
                    auto low=uint64_t(u.d)+p.delta.at(u.a)+q.plain.at(u.b);
                    if(low>=row.stop){++rejected;continue;}
                    floor=min(floor,D(low));kept.push_back(u);
                }
                first=e.end;
                if(floor==row.stop){++discarded;continue;}
                if(floor<e.floor)throw logic_error("weaker residual");
                stronger+=floor>e.floor;
                block.push_back({floor,e.cell,prev,V(kept.size())});
            }
            stable_sort(block.begin(),block.end(),[](Block a,Block b){return a.floor<b.floor;});
            row.targets.clear();row.pairs.clear();
            for(auto [f,cell,start,end]:block){
                row.pairs.insert(row.pairs.end(),kept.begin()+start,kept.begin()+end);
                row.targets.push_back({cell,f,PortalMap::limit(row.pairs.size())});
            }
            row.pairs.shrink_to_fit();row.targets.shrink_to_fit();
            t.targets+=row.targets.size();t.pairs+=row.pairs.size();
        }
        seconds+=now()-start;
    }
};
} // namespace lab
