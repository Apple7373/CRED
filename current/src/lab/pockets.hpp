#pragma once
#include "base.hpp"
#include <span>
namespace lab {
// Keep only original edges that admit no equally short alternative.
// Simple positive undirected graph, already minimized parallel edges.
// Distances are seeded with *all* one-edge walks from s. A second way of
// reaching a direct target t through any intermediate vertex is a witness,
// including exact equality. No edge is erased until every search ends.
struct Essential {
    using U=uint64_t;
    U edges=0,strict=0,equal=0,scans=0,popped=0;
    double seconds=0;
    explicit Essential(Graph& g){
        auto begin=now();V n=g.size()-1;
        vector<D> best(n+1,INF);
        vector<char> via(n+1);
        vector<V> touched;
        vector<pair<V,V>> drop;
        vector<Hit> heap;
        auto offer=[&](V x,D d){
            heap.emplace_back(d,x);push_heap(heap.begin(),heap.end(),greater<Hit>());
        };
        for(V x=1;x<=n;++x){
            edges+=g[x].size();
            if(g[x].size()<=1)continue;
            D stop=0;
            for(auto e:g[x])if(x<e.v&&g[e.v].size()>1)stop=max(stop,e.w);
            if(!stop)continue;
            best[x]=0;
            for(auto e:g[x]){
                if(e.w>stop)continue;
                best[e.v]=e.w;touched.push_back(e.v);
                if(e.w<stop&&g[e.v].size()>1)offer(e.v,e.w);
            }
            while(!heap.empty()){
                pop_heap(heap.begin(),heap.end(),greater<Hit>());
                auto [d,v]=heap.back();heap.pop_back();
                if(d!=best[v])continue;
                ++popped;scans+=g[v].size();
                for(auto e:g[v]){
                    D next=d+e.w; // both strictly below 2^31
                    if(next>stop||next>best[e.v])continue;
                    via[e.v]=1;
                    if(next==best[e.v])continue;
                    if(best[e.v]==INF)touched.push_back(e.v);
                    best[e.v]=next;
                    if(next<stop&&g[e.v].size()>1)offer(e.v,next);
                }
            }
            for(auto e:g[x])if(x<e.v&&via[e.v]){
                if(best[e.v]<e.w)++strict;else ++equal;
                drop.emplace_back(x,e.v);
            }
            for(auto v:touched){best[v]=INF;via[v]=0;}
            touched.clear();best[x]=INF;
        }
        edges/=2;
        auto remove=[&](V x,V v){
            auto& list=g[x];
            auto it=find_if(list.begin(),list.end(),[&](Edge e){return e.v==v;});
            if(it==list.end())throw invalid_argument("asymmetric edge");
            list.erase(it);
        };
        for(auto [x,y]:drop){remove(x,y);remove(y,x);}
        seconds=now()-begin;
    }
};

// The vertex-block incidence graph is a forest. Tarjan DFS emits each
// block after all child blocks. Include bridges as two-vertex blocks.
// A singleton connected component has no block.
struct BlockForest{
    using U=uint64_t;
    struct Component{V root,begin,end;};
    V n,max_block=0;
    vector<V> members,start{0};
    vector<Component> comps;
    U bridges=0;
    double seconds=0;
    V count()const{return start.size()-1;}
    span<const V> row(V b)const{
        return span<const V>(members).subspan(start[b],start[b+1]-start[b]);
    }
    explicit BlockForest(const Graph& g):n(g.size()-1){
        auto t=now();
        check(n&&n<UINT32_MAX/2,"bad forest size");
        vector<V> first(n+1),low(n+1),next(n+1),path,open;
        V tick=0;
        auto enter=[&](V v){
            first[v]=low[v]=++tick;
            path.push_back(v);open.push_back(v);
        };
        for(V root=1;root<=n;++root)if(!first[root]){
            V from=count();enter(root);
            while(!path.empty()){
                auto x=path.back();
                if(next[x]<g[x].size()){
                    V y=g[x][next[x]++].v;
                    if(!first[y])enter(y);
                    else if(path.size()<2||path[path.size()-2]!=y)low[x]=min(low[x],first[y]);
                    continue;
                }
                path.pop_back();
                if(path.empty())break;
                V p=path.back();low[p]=min(low[p],low[x]);
                if(low[x]<first[p])continue;
                for(;;){
                    if(open.empty())throw logic_error("empty component stack");
                    V u=open.back();open.pop_back();members.push_back(u);
                    if(u==x)break;
                }
                members.push_back(p);
                V m=V(members.size())-start.back();bridges+=m==2;max_block=max(max_block,m);
                start.push_back(members.size());
            }
            check(open.size()==1&&open.back()==root,"bad component end");open.clear();
            comps.push_back({root,from,count()});
        }
        check(members.size()==size_t(n)-comps.size()+count(),"nonforest incidence graph");
        seconds=now()-t;
    }

    struct Cut{
        vector<char> keep;
        vector<V> gate;
        V vertices=0,removed=0,small=0,cyclic=0,largest=0,forced=0;
        U tables=0;
        double seconds=0;
    };
    // Pin the vertices in all blocks larger than limit, together with
    // optional user-specified vertices. Choose the unique least closed
    // kernel containing those pins in each essential-edge component.
    Cut select(V limit,vector<char> required={})const{
        auto t=now();Cut out;
        if(required.empty())required.resize(n+1);
        check(limit>=1&&required.size()==size_t(n)+1,"bad vertex-block cutoff");
        auto& mark=out.keep;mark=move(required);mark[0]=0;
        for(V b=0;b<count();++b){
            auto r=row(b);if(r.size()>limit)for(V v:r)mark[v]=1;
        }
        vector<V> sum(n+1);out.gate.resize(count());
        for(V v=1;v<=n;++v)sum[v]=!!mark[v];
        for(auto [root,begin,end]:comps){
            for(V b=begin;b<end;++b){
                auto r=row(b);V p=r.back();
                for(auto v:r)if(v!=p)sum[p]+=sum[v];
            }
            V total=sum[root];if(!total){mark[root]=1;total=1;}
            out.forced+=total;
            for(V b=begin;b<end;++b){
                auto r=row(b);V p=r.back(),remaining=total,sides=0,gate=p;
                for(auto v:r)if(v!=p&&sum[v]){
                    ++sides;remaining-=sum[v];gate=v;
                }
                if(remaining){++sides;gate=p;}
                if(sides>=2){for(auto v:r)mark[v]=1;continue;}
                if(!sides||r.size()>limit)throw logic_error("no legal block exit");
                out.gate[b]=gate;out.removed+=r.size()-1;++out.small;
                out.largest=max<V>(out.largest,r.size());
                if(r.size()>2){++out.cyclic;out.tables+=r.size()*r.size();}
            }
        }
        for(V x=1;x<=n;++x)out.vertices+=!!mark[x];
        check(out.vertices+out.removed==n,"owner count");
        out.seconds=now()-t;return out;
    }
};

// In a removed block all vertices other than its gate are children of that
// gate. Store true shortest distances, not the length of a spanning tree.
// The one possible correction to the star metric is the branching block.
struct PocketMetric{
    struct Point{V base=0;uint16_t width=0,lane=0;};
    vector<Point> pt;
    vector<D> costs;
    D same(const Core& c,V x,V y)const{
        V a=x,b=y,u=0,v=0;
        if(c.id[x]!=c.id[y])throw logic_error("different anchors in local lookup");
        while(a!=b){
            if(c.offset[a]>c.offset[b]){u=a;a=c.par[a];}
            else{v=b;b=c.par[b];}
        }
        uint64_t d=uint64_t(c.offset[x])+c.offset[y]-2ull*c.offset[a];
        if(u&&v&&!pt.empty()){
            auto l=pt[u],r=pt[v];
            if(l.width&&l.base==r.base&&r.width){
                auto between=costs[size_t(l.base)+l.lane*l.width+r.lane];
                d=uint64_t(c.offset[x]-c.offset[u])+(c.offset[y]-c.offset[v])+between;
            }
        }
        return D(min<uint64_t>(INF,d));
    }
    size_t bytes()const{return sizeof(*this)+pt.capacity()*sizeof(Point)+4*costs.capacity();}
};
struct PocketCore:Core {
    PocketMetric local;
    V depth=0,max_group=0;
    uint64_t core_edges=0;
    double seconds=0;
    PocketCore(const Graph& full,const BlockForest& f,const BlockForest::Cut& s):Core(ArchiveLoad{}){
        auto t=now();V n=f.n;
        check(s.largest<=65535&&s.tables<UINT32_MAX&&full.size()==size_t(n)+1,"local graph exceeds address width");
        par.resize(n+1);step.resize(n+1);root.resize(n+1);id.resize(n+1);offset.resize(n+1);
        orig.reserve(size_t(s.vertices)+1);orig.push_back(0);peeled.reserve(s.removed);
        for(V v=1;v<=n;++v)if(s.keep[v]){par[v]=root[v]=v;id[v]=orig.size();orig.push_back(v);}
        vector<V> map;
        if(s.tables){
            local.pt.resize(n+1);map.resize(n+1,UINT32_MAX);local.costs.reserve(s.tables);
        }
        for(V b=0;b<f.count();++b)if(V gate=s.gate[b]){
            auto r=f.row(b);V w=r.size();
            if(w==2){
                V x=r[0]==gate?r[1]:r[0];
                for(auto e:full[x])if(e.v==gate){step[x]=e.w;break;}
                if(!step[x]||par[x])throw logic_error("bad bridge");
                par[x]=gate;continue;
            }
            V base=local.costs.size();
            local.costs.resize(size_t(base)+w*w,INF);
            auto a=local.costs.data()+base;
            for(V i=0;i<w;++i)map[r[i]]=i;
            for(V i=0;i<w;++i){
                a[i*w+i]=0;
                for(auto e:full[r[i]])if(map[e.v]<w)a[i*w+map[e.v]]=e.w;
            }
            for(V k=0;k<w;++k)for(V i=0;i<w;++i)if(a[i*w+k]<INF){
                D d=a[i*w+k];
                for(V j=0;j<w;++j)a[i*w+j]=min(a[i*w+j],d+a[k*w+j]);
            }
            for(V i=0;i<w;++i)if(V x=r[i];x!=gate){
                if(par[x]||a[i*w+map[gate]]>=INF)throw logic_error("bad block ownership");
                par[x]=gate;step[x]=a[i*w+map[gate]];
                local.pt[x]={base,uint16_t(w),uint16_t(i)};
            }
            for(V x:r)map[x]=UINT32_MAX;
        }
        vector<V>().swap(map);
        // The non-gate parents form a directed forest. Resolve entrances
        // in linear time, retaining the original IDs at every update.
        vector<V> path,levels(n+1),mass(orig.size(),1);
        for(V v=1;v<=n;++v)if(!id[v]){
            V u=v;
            while(!id[u]){
                if(!par[u]||path.size()>=n)throw logic_error("disconnected pocket");
                path.push_back(u);u=par[u];
            }
            while(!path.empty()){
                V x=path.back();path.pop_back();
                auto y=par[x];
                if(uint64_t(offset[y])+step[x]>=INF)throw overflow_error("pocket distance overflow");
                offset[x]=offset[y]+step[x];id[x]=id[y];root[x]=root[y];
                depth=max(depth,levels[x]=levels[y]+1);++mass[id[x]];peeled.push_back(x);
            }
        }
        reverse(peeled.begin(),peeled.end());
        max_group=*max_element(mass.begin()+1,mass.end());
        g.resize(orig.size());
        for(V x=1;x<orig.size();++x)for(auto e:full[orig[x]])if(s.keep[e.v]){
            g[x].push_back({id[e.v],e.w});++core_edges;
        }
        core_edges/=2;
        check(peeled.size()==s.removed&&orig.size()==size_t(s.vertices)+1&&local.costs.size()==s.tables,"pocket accounting");
        seconds=now()-t;
    }
};
} // namespace lab
