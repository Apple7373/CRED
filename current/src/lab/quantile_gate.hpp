#pragma once
#include "volume.hpp"
// Exact H-th original vertex distance through a truncated portal search.
// The resulting row guard is valid for EVERY query site in the cell.
// None of the auxiliary structures are needed online.
namespace lab::gate {
using U=uint64_t;
using volume::Slices;
using volume::Group;
using volume::needed;
struct Metrics{
    U contacts=0,basis=0,skipped=0,triangle=0,probes=0,stops=0,checks=0;
    U settled=0,regions=0,refined=0,leaves=0,individual=0,inside=0,equal=0;
    U cuts=0,terms=0;
    double initial_s=0,envelope_s=0,profile_s=0,census_s=0,total_s=0;
};
struct Interval{
    D lo=INF,hi=0;
    void add(D d){lo=min(lo,d);hi=max(hi,d);}
};
// For each group and each of its target portals, store two scalars.
// A whole cell is the root and the disjoint kd groups are its leaves.
struct Boxes {
    const Slices& s;
    vector<V> coarse,fine;
    vector<Interval> table;
    explicit Boxes(const Slices& s):s(s),coarse(s.member.size()),fine(s.part.size()){
        size_t size=s.sites;
        for(auto& b:s.m.cells)size+=b.port.size();
        PortalMap::limit(size);table.reserve(size);
        for(V b=1;b<s.member.size();++b){
            V n=s.m.cells[b].port.size();
            if(!n)continue;
            coarse[b]=V(table.size());table.resize(table.size()+n);
            for(V k:s.groups[b]){
                fine[k]=V(table.size());table.resize(table.size()+n);
                auto& g=s.part[k];
                for(V j=g.first;j<g.last;++j){
                    V id=s.member[b][j];
                    for(V t=0;t<n;++t)table[fine[k]+t].add(s.entry(id,t));
                }
                for(V t=0;t<n;++t){
                    auto& a=table[coarse[b]+t];auto& p=table[fine[k]+t];
                    a.lo=min(a.lo,p.lo);a.hi=max(a.hi,p.hi);
                }
            }
        }
    }
};
struct Tile {
    D lo,hi;
    V id,weight;
};
struct Cuts{
    vector<Tile> tile;
    vector<U> key;
    void clear(){tile.clear();}
    // Group ties need no further ordering when only the distance is requested.
    D select(V rank,bool high){
        key.clear();
        for(auto z:tile)key.push_back((U(high?z.hi:z.lo)<<32)|z.weight);
        sort(key.begin(),key.end());
        for(U u:key){
            if(rank<=V(u))return D(u>>32);
            rank-=V(u);
        }
        return INF;
    }
};
struct Probe{
    const Slices& s;
    const PortalMap& m;
    const Boxes& boxes;
    Metrics& log;
    vector<char> seen;
    vector<V> touched,cells,ports;
    vector<Hit> queue;
    vector<D> dist,individual;
    Cuts root,small;
    V origin=0,home=0;
    explicit Probe(const Boxes& b,Metrics& z)
     :s(b.s),m(s.m),boxes(b),log(z),seen(m.cells.size()),dist(m.overlay.size(),INF){}
    void reach(V x,D maximum){
        for(V b:cells)seen[b]=false;
        cells.clear();
        for(V p:touched)dist[p]=INF;
        touched.clear();
        origin=x;auto& z=m.node[x];home=z.cell;
        seen[home]=true;cells.push_back(home);
        auto put=[&](V p,D value){
            if(value>maximum||value>=dist[p])return;
            if(dist[p]==INF)touched.push_back(p);
            dist[p]=value;queue.emplace_back(value,p);
            push_heap(queue.begin(),queue.end(),greater<Hit>());
        };
        auto& start=m.cells[home].port;
        for(V i=0;i<start.size();++i)put(start[i],m.arm[z.arm+i]);
        while(!queue.empty()){
            pop_heap(queue.begin(),queue.end(),greater<Hit>());
            auto [d,p]=queue.back();queue.pop_back();
            if(dist[p]!=d)continue;
            ++log.settled;
            for(auto e:m.rev[p])if(!seen[e.cell]){
                seen[e.cell]=true;cells.push_back(e.cell);
            }
            for(auto e:m.overlay[p])put(e.v,d+e.w);
        }
    }
    Interval band(V b,V offset)const{
        // Truncate every absent portal to infinity. This preserves all
        // true scores <= the certified search limit. Home may avoid ports.
        Interval v{b==home?0u:INF,INF};
        auto& p=m.cells[b].port;
        for(V j=0;j<p.size();++j){
            D d=dist[p[j]];auto a=boxes.table[offset+j];
            v.lo=min(v.lo,d+a.lo);v.hi=min(v.hi,d+a.hi);
        }
        return v;
    }
    void expand(V i,D cap){
        auto g=s.part[i];V b=g.cell;
        auto ids=s.member[b].data();
        log.individual+=g.weight();
        if(b==home){
            log.inside+=g.weight();
            for(V j=g.first;j<g.last;++j){
                V y=ids[j];
                D v=min(INF,m.same(origin,s.core.id[y])+s.core.offset[y]);
                if(v<=cap)individual.push_back(v);
            }
            return;
        }
        auto& p=m.cells[b].port;
        // Only a portal with a viable group minimum can realize a key <= cap.
        ports.clear();
        for(V j=0;j<p.size();++j){
            D d=dist[p[j]];
            if(d<INF&&d+boxes.table[boxes.fine[i]+j].lo<=cap)ports.push_back(j);
        }
        log.terms+=U(g.weight())*ports.size();
        for(V j=g.first;j<g.last;++j){
            V y=ids[j];D best=INF;
            auto a=&m.arm[m.node[s.core.id[y]].arm];
            for(V t:ports)best=min(best,dist[p[t]]+a[t]);
            best=min(INF,best+s.core.offset[y]);
            if(best<=cap)individual.push_back(best);
        }
    }
    // Return exact rank, except that a rank below floor can be replaced
    // by ANY valid upper bound below floor. This is sufficient both for
    // taking a maximum and for the subsequent Lipschitz pruning.
    D select(V x,V rank,D floor,D maximum){
        if(!rank)throw invalid_argument("rank must be positive");
        if(maximum<floor)return maximum;
        ++log.probes;
        reach(x,maximum);root.clear();
        for(V b:cells){
            auto a=band(b,boxes.coarse[b]);++log.regions;
            if(a.lo<=maximum)root.tile.push_back({a.lo,a.hi,b,V(s.member[b].size())});
        }
        D high=min(maximum,root.select(rank,true));
        if(high<floor){++log.stops;return high;}
        D low=max(floor,root.select(rank,false));
        if(low>high)throw logic_error("cell rank bracket");
        if(low==high&&low>floor)return low;
        V left=rank;
        small.clear();
        for(auto v:root.tile){
            if(v.hi<low){
                if(v.weight>=left){++log.stops;return low-1;}
                left-=v.weight;continue;
            }
            if(v.lo>high)continue;
            ++log.refined;
            for(V i:s.groups[v.id]){
                auto a=band(v.id,boxes.fine[i]);
                ++log.leaves;
                if(a.hi<low){
                    if(s.weight[i]>=left){++log.stops;return low-1;}
                    left-=s.weight[i];continue;
                }
                if(a.lo<=high)small.tile.push_back({a.lo,a.hi,i,s.weight[i]});
            }
        }
        high=min(high,small.select(left,true));
        // Groups already charged as being below floor may nevertheless
        // outrank a smaller value. Only floor-1 is safe for later pruning.
        if(high<floor){++log.stops;return floor-1;}
        low=max(low,small.select(left,false));
        if(low>high)throw logic_error("subgroup rank bracket");
        if(low==high&&low>floor)return low;
        individual.clear();
        for(auto v:small.tile){
            if(v.hi<low){
                if(v.weight>=left){++log.stops;return low-1;}
                left-=v.weight;continue;
            }
            if(v.lo>high)continue;
            if(v.hi==v.lo){
                individual.insert(individual.end(),v.weight,v.lo);log.equal+=v.weight;continue;
            }
            expand(v.id,high);
        }
        if(individual.size()<left){
            if(high<INF)throw logic_error("incomplete H-th rank");
            return INF;
        }
        nth_element(individual.begin(),individual.begin()+left-1,individual.end());
        D answer=individual[left-1];
        if(answer<floor){++log.stops;return floor-1;}
        if(answer>high||answer<low)throw logic_error("empty final rank interval");
        return answer;
    }
};
struct Witness{V vertex=0;D mu=0,rank=0;};
struct Basis {
    const Slices& s;
    vector<vector<V>> core;
    vector<D> mu;
    U total=0;
    explicit Basis(const Slices& z):s(z),core(z.member.size()),mu(s.m.node.size(),INF){
        auto& m=s.m;
        for(V x=1;x<m.node.size();++x){
            auto& a=m.node[x];V n=m.cells[a.cell].port.size();
            if(n){auto row=m.arm.data()+a.arm;mu[x]=*min_element(row,row+n);}
        }
        for(V b=1;b<s.contact.size();++b)for(V x:s.contact[b]){
            bool dominated=false;
            for(auto e:s.core.g[x])if(m.node[e.v].cell==b&&mu[e.v]+e.w==mu[x]){dominated=true;break;}
            if(!dominated){core[b].push_back(x);++total;}
        }
    }
};
struct Result{
    Metrics log;
    vector<D> limit;
    vector<V> cap;
    vector<Witness> tight;
    V groups=0;
    // A coarse envelope, one value per portal. Do not sort all
    // vertices of the home cell at every exposed contact.
    static vector<D> envelope(const Core& c,const PortalMap& m,V h){
        Slices z(c,m,0);
        SweepGraph net(relay::Network::hierarchy(m));
        volume::Ranked rank(z,net,h,true);
        vector<D> tau(net.n+1,INF);
        for(V i=1;i<=net.n;++i)
            if(rank.mass[i]>=h)tau[i]=site_distance(rank.rows[i].back());
        return tau;
    }
    Result(const Core& c,const PortalMap& m,V width,V h,bool pruning=true)
       :limit(m.cells.size()),tight(m.cells.size()){
        check(h>0,"positive coverage");
        double t=now();auto tau=envelope(c,m,h);log.envelope_s=now()-t;
        double start=now();
        {
            Slices s(c,m,width);Basis basis(s);Boxes boxes(s);Probe probe(boxes,log);
            groups=V(s.part.size());log.contacts=s.exposed;log.basis=basis.total;
            log.initial_s=now()-start;start=now();
            vector<Hit> candidates,previous;
            for(V b=1;b<m.cells.size();++b){
                auto& p=m.cells[b].port;if(p.empty())continue;
                candidates.clear();previous.clear();
                for(V x:basis.core[b]){
                    auto src=m.arm.data()+m.node[x].arm;
                    D up=INF;
                    for(V j=0;j<p.size();++j)up=min(up,src[j]+tau[p[j]]);
                    candidates.emplace_back(needed(up,basis.mu[x]),x);
                }
                if(candidates.empty())throw logic_error("empty irredundant contacts");
                sort(candidates.begin(),candidates.end(),greater<Hit>());
                D winner=0;
                for(auto [raw,x]:candidates){
                    if(winner==INF||raw<=winner){++log.skipped;continue;}
                    D mu=basis.mu[x];
                    D upper=raw==INF?INF:mu+raw-1;
                    if(pruning)for(auto [value,y]:previous){
                        ++log.checks;
                        upper=min(upper,value+m.same(x,y));
                        if(needed(upper,mu)<=winner)break;
                    }
                    if(needed(upper,mu)<=winner){++log.triangle;continue;}
                    D floor=pruning?min(INF,mu+winner):0;
                    D v=probe.select(x,h,floor,upper);
                    previous.emplace_back(v,x);
                    if(needed(v,mu)>winner){
                        winner=needed(v,mu);tight[b]={x,mu,v};++log.cuts;
                    }
                }
                limit[b]=winner;
            }
        }
        log.profile_s=now()-start;start=now();
        cap=volume::Census(m).caps(limit);log.census_s=now()-start;
        log.total_s=now()-t;
    }
};
} // namespace lab::gate
