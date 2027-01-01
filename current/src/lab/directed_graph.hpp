#pragma once
#include "base.hpp"

namespace lab::dr {
using Cost=uint64_t;
using Item=pair<Cost,V>;
using Best=vector<Item>;
constexpr Cost inf=Cost(1)<<62;
struct Arc {V y;Cost w;};
using Digraph=vector<vector<Arc>>;
inline Cost plus(Cost a,Cost b){return min(inf,a+b);}
inline Cost plus(Cost a,Cost b,Cost c){return min(inf,a+b+c);}
inline void push_min(vector<Arc>& row,V y,Cost w){
    for(auto& e:row)if(e.y==y){e.w=min(e.w,w);return;}
    row.push_back({y,w});
}
inline void valid(const Digraph& g){
    check(!g.empty()&&g.size()<=UINT32_MAX&&g[0].empty(),"graph must use one-based vertex IDs");
    Cost total=0;
    for(size_t x=1;x<g.size();++x)for(auto [y,w]:g[x]){
        check(y&&y<g.size()&&w&&w<inf-total,"invalid arc or distance range");
        total+=w;
    }
}
inline Digraph load(const string& tag,bool symmetric=false){
    ifstream f("build/regions/"+tag+".arcs");
    size_t n,m;check(bool(f>>n>>m)&&n>0&&n<UINT32_MAX,"invalid directed file "+tag);
    Digraph g(n+1);
    for(size_t i=0;i<m;++i){
        V a,b;Cost w;check(bool(f>>a>>b>>w)&&a&&b&&a<=n&&b<=n&&a!=b,"bad arc");
        push_min(g[a],b,w);if(symmetric)push_min(g[b],a,w);
    }
    string extra;check(!(f>>extra),"trailing arcs");valid(g);return g;
}
inline Digraph reversed(const Digraph& g){
    Digraph r(g.size());
    for(V x=1;x<g.size();++x)for(auto [y,w]:g[x])r[y].push_back({x,w});
    return r;
}
template<class T>size_t ext(const vector<T>& a){return a.capacity()*sizeof(T);}
inline size_t bytes(const Digraph& g){
    size_t v=ext(g);for(auto& row:g)v+=ext(row);return v;
}
struct Oracle {
    const Digraph& g;
    vector<char> live;
    vector<V> used;
    vector<Cost> d;
    Best heap;
    uint64_t visits=0;
    explicit Oracle(const Digraph& a,const vector<V>& init={}):g(a),live(g.size()),d(g.size(),inf){
        for(V x:init)change('i',x);
    }
    void change(char op,V x){
        if(!x||x>=g.size()||(op!='i'&&op!='d')||bool(live[x])!=(op=='d'))
            throw invalid_argument("invalid reference edit");
        live[x]=(op=='i');
    }
    template<bool All=false>Best ask(V x,V k){
        if(!x||x>=g.size())throw out_of_range("reference source");
        Best out;out.reserve(min<size_t>(k,g.size()));
        if(!k)return out;
        for(auto v:used)d[v]=inf;
        used.clear();heap.clear();
        auto offer=[&](V v,Cost z){
            if(z>=d[v])return;
            if(d[v]==inf)used.push_back(v);
            d[v]=z;heap.emplace_back(z,v);push_heap(heap.begin(),heap.end(),greater<Item>());
        };
        offer(x,0);
        while(!heap.empty()){
            auto [dist,v]=heap.front();pop_heap(heap.begin(),heap.end(),greater<Item>());heap.pop_back();
            if(dist!=d[v])continue;
            ++visits;
            // All weights are positive, hence the heap's second key is sufficient at ties.
            if(All||live[v]){out.emplace_back(dist,v);if(out.size()==k)break;}
            for(auto [y,w]:g[v])offer(y,dist+w);
        }
        return out;
    }
    size_t bytes()const{return sizeof(*this)+dr::bytes(g)+ext(live)+ext(used)+ext(d)+ext(heap);}
};

// Each peeled edge has separate up/down costs. Prefix counts mark missing
// arcs; prefix sums include finite costs only. Thus a missing arc *above*
// the LCA never invalidates a same-tree answer below it.
struct Pendants {
    struct Node{
        V root=0,depth=0,up_gap=0,down_gap=0;
        Cost up=0,down=0;
        Cost outward()const{return up_gap?inf:up;}
        Cost inward()const{return down_gap?inf:down;}
    };
    vector<Node> path;
    vector<vector<V>> jump;
    vector<V> original;
    Digraph g;
    explicit Pendants(const Digraph& input,bool peel=true){
        valid(input);V n=input.size()-1;
        struct Both{V y;Cost out=inf,in=inf;};
        vector<vector<Both>> weak(n+1);
        auto find=[&](V x,V y)->Both&{
            auto& a=weak[x];for(auto& e:a)if(e.y==y)return e;
            a.push_back({y});return a.back();
        };
        for(V x=1;x<=n;++x)for(auto [y,w]:input[x])if(x!=y){
            auto& a=find(x,y);a.out=min(a.out,w);
            auto& b=find(y,x);b.in=min(b.in,w);
        }
        vector<V> degree(n+1),parent(n+1),order;
        vector<Cost> up(n+1),down(n+1);queue<V> q;
        for(V v=1;v<=n;++v){
            degree[v]=weak[v].size();parent[v]=v;
            if(peel&&degree[v]==1)q.push(v);
        }
        while(!q.empty()){
            V x=q.front();q.pop();if(degree[x]!=1)continue;
            for(auto e:weak[x])if(parent[e.y]==e.y){
                parent[x]=e.y;up[x]=e.out;down[x]=e.in;order.push_back(x);
                if(--degree[e.y]==1)q.push(e.y);
                break;
            }
        }
        path.resize(n+1);original.push_back(0);
        for(V x=1;x<=n;++x)if(parent[x]==x){
            path[x].root=original.size();original.push_back(x);
        }
        V max_depth=0;
        for(auto it=order.rbegin();it!=order.rend();++it){
            V v=*it;auto& t=path[v];t=path[parent[v]];++t.depth;
            if(up[v]==inf)++t.up_gap;else t.up+=up[v];
            if(down[v]==inf)++t.down_gap;else t.down+=down[v];
            max_depth=max(max_depth,t.depth);
        }
        if(max_depth){
            jump.push_back(move(parent));
            for(V j=1;j<bit_width(max_depth);++j){
                auto& a=jump.back();vector<V> b(n+1);
                for(V i=1;i<=n;++i)b[i]=a[a[i]];
                jump.push_back(move(b));
            }
        }
        g.resize(original.size());
        for(V i=1;i<g.size();++i)for(auto e:weak[original[i]])if(!path[e.y].depth&&e.out<inf)
            g[i].push_back({path[e.y].root,e.out});
    }
    Cost tree(V x,V y)const{
        V u=x,v=y;
        if(path[u].depth<path[v].depth)swap(u,v);
        for(V skip=path[u].depth-path[v].depth;skip;skip&=skip-1)
            u=jump[countr_zero(skip)][u];
        if(u!=v){
            for(size_t j=jump.size();j--;)
                if(jump[j][u]!=jump[j][v]){u=jump[j][u];v=jump[j][v];}
            u=jump[0][u];
        }
        auto& l=path[u];auto& a=path[x];auto& b=path[y];
        return a.up_gap==l.up_gap&&b.down_gap==l.down_gap?a.up-l.up+b.down-l.down:inf;
    }
    size_t bytes()const{
        size_t n=sizeof(*this)+ext(path)+ext(jump)+ext(original)+dr::bytes(g);
        for(auto& row:jump)n+=ext(row);return n;
    }
};

// Unweighted distances guide *only the partition*. Every shortest path
// computation below uses the directed original costs.
struct Split {
    vector<vector<V>> adj,blocks;
    vector<V> member,l,r;
    V target,stamp=0;
    explicit Split(const Digraph& g,V cap):adj(g.size()),member(g.size()),l(g.size()),r(g.size()),target(cap){
        check(cap>0,"zero region size");
        for(V x=1;x<g.size();++x)for(auto e:g[x]){
            adj[x].push_back(e.y);adj[e.y].push_back(x);
        }
        for(auto& a:adj){sort(a.begin(),a.end());a.erase(unique(a.begin(),a.end()),a.end());}
        vector<V> all(g.size()-1);iota(all.begin(),all.end(),1u);
        split(move(all));
    }
    void split(vector<V> ids){
        if(ids.empty())return;
        if(ids.size()<=target){sort(ids.begin(),ids.end());blocks.push_back(move(ids));return;}
        V mark=++stamp;
        for(V x:ids)member[x]=mark;
        vector<V> q;q.reserve(ids.size());
        auto bfs=[&](V s,vector<V>& d){
            for(V x:ids)d[x]=UINT32_MAX;
            q.clear();d[s]=0;q.push_back(s);
            for(size_t i=0;i<q.size();++i){
                V x=q[i];
                for(V y:adj[x])if(member[y]==mark&&d[y]==UINT32_MAX){
                    d[y]=d[x]+1;q.push_back(y);
                }
            }
            return q.back();
        };
        V a=bfs(ids.front(),l);
        if(q.size()!=ids.size()){
            // Separate disconnected pieces. Pack small pieces in size order
            // to avoid a quadratic array of singleton component pairs.
            vector<vector<V>> parts;
            for(V x:ids)l[x]=0;
            for(V s:ids)if(!l[s]){
                parts.push_back({s});l[s]=1;auto& p=parts.back();
                for(size_t i=0;i<p.size();++i)for(V y:adj[p[i]])if(member[y]==mark&&!l[y]){
                    l[y]=1;p.push_back(y);
                }
            }
            vector<V> tail;
            for(auto& p:parts)if(p.size()>target)split(move(p));else{
                if(tail.size()+p.size()>target){blocks.push_back(move(tail));tail.clear();}
                tail.insert(tail.end(),p.begin(),p.end());
            }
            if(!tail.empty())blocks.push_back(move(tail));
            return;
        }
        V b=bfs(a,l);bfs(b,r);
        sort(ids.begin(),ids.end(),[&](V x,V y){
            return tuple{int64_t(l[x])-r[x],l[x],x}<tuple{int64_t(l[y])-r[y],l[y],y};
        });
        size_t k=ids.size()/2;
        // Prefer complete BFS fronts within the central fifth.
        size_t best=ids.size();
        for(size_t i=2*ids.size()/5;i<=3*ids.size()/5;++i)if(i&&i<ids.size()){
            V x=ids[i-1],y=ids[i];
            auto cost=(int64_t(l[x])-r[x]==int64_t(l[y])-r[y]?ids.size():0)+size_t(abs(int64_t(i)-int64_t(ids.size()/2)));
            if(cost<best){best=cost;k=i;}
        }
        vector<V> right(ids.begin()+k,ids.end());ids.resize(k);
        split(move(ids));split(move(right));
    }
};
} // namespace lab::dr
