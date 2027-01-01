#pragma once
#include "base.hpp"
namespace lab {
// rank increases from a vertex removed early (leaf) to a vertex removed last (root).
// ALL distances on fill edges are valley distances, i.e. only already removed
// vertices are allowed as intermediate vertices. port is the first original edge
// as seen from the higher endpoint, recorded as a bit in its adjacency order.
struct Arc{V v; D w; uint32_t port;};
inline uint32_t port_of(const Graph& g,V h,V x){
    for(size_t j=0;j<g[h].size();j++)if(g[h][j].v==x)return j<32?(1u<<j):0;
    throw logic_error("not an edge");
}
struct Hierarchy{
    vector<V> ord,rank,parent,depth;
    vector<vector<Arc>> up;
    size_t arcs=0,anc=0;uint32_t height=0,width=0;
    static vector<CutMeta> metadata(const string& code,bool peel,const string& method,size_t n){
        if(method=="md"||method=="ht")return {};
        string suffix=method.starts_with("mix")?"."+method:"";
        return read_order("build/"+code+"."+to_string(peel)+suffix+".ord",n);
    }
    // For minimum-degree variants the graph topology is used only to pick an
    // order. The common fill routine below then computes the weighted shortcuts.
    static vector<V> minimum_degree(const Graph& g,const vector<char>& frozen,bool htsp=false){
        V n=g.size()-1;vector<vector<V>> adj(n+1);
        using Key=tuple<uint32_t,uint32_t,V>;
        vector<V> deleted(n+1);
        vector<char> alive(n+1,1),changed(n+1);
        priority_queue<Key,vector<Key>,greater<Key>> pq;
        for(V x=1;x<=n;x++){
            for(auto e:g[x])adj[x].push_back(e.v);
            if(!frozen[x])pq.emplace(adj[x].size(),0,x);
        }
        vector<V> result;result.reserve(n);
        while(!pq.empty()){
            auto [deg,removed,x]=pq.top();pq.pop();
            if(htsp){
                // HTSP-main H2H.cpp: the key stored in Deg is refreshed
                // only when x reaches its front. NeighborComOrderGenerate
                // also inserts (y,y), exactly once for every affected y.
                // Use a degree offset to model that entry, not a graph loop.
                V current=adj[x].size()+unsigned(deleted[x]!=0);
                if(deg!=current){pq.emplace(current,0,x);continue;}
            }else if(!alive[x]||deg!=adj[x].size()||removed!=deleted[x])continue;
            result.push_back(x);alive[x]=0;
            for(V y:adj[x]){
                auto& a=adj[y];auto pos=find(a.begin(),a.end(),x);
                check(pos!=a.end(),"asymmetric fill");
                *pos=a.back();a.pop_back();deleted[y]++;
                if(frozen[y])continue; // no need to fill frozen--frozen edges for this stage
                for(V v:a)changed[v]=1;
                for(V z:adj[x])if(z!=y && !changed[z]){
                    a.push_back(z);
                    if(frozen[z])adj[z].push_back(y);
                }
                for(V v:a)changed[v]=0;
                if(!htsp)pq.emplace(a.size(),deleted[y],y);
            }
            vector<V>().swap(adj[x]);
        }
        return result;
    }
    static vector<V> choose_order(const Graph& g,const vector<CutMeta>& cuts,const string& method){
        V n=g.size()-1;
        if(method=="md" || method=="ht")return minimum_degree(g,vector<char>(n+1),method=="ht");
        check(cuts.size()==g.size(),"cut metadata missing");
        vector<V> seq(n);iota(seq.begin(),seq.end(),1);
        sort(seq.begin(),seq.end(),[&](V a,V b){
            if(cuts[a].depth!=cuts[b].depth)return cuts[a].depth>cuts[b].depth;
            return a<b;
        });
        if(method=="ct")return seq;
        check(method.starts_with("hy")||method.starts_with("mix"),"expected ct, md, ht, mix<size> or hy<levels>");
        unsigned levels=method.starts_with("mix")?UINT32_MAX:stoul(method.substr(2));
        vector<char> frozen(n+1);
        for(V z:seq)frozen[z]=cuts[z].level<levels;
        auto lower=minimum_degree(g,frozen);
        for(V z:seq)if(frozen[z])lower.push_back(z);
        return lower;
    }
    Hierarchy(const Graph& g, vector<V> order):ord(move(order)){
        V n=g.size()-1;check(n==ord.size(),"bad order length");
        rank.resize(n+1);parent.resize(n+1);depth.resize(n+1);up.resize(n+1);
        for(V r=0;r<n;r++){check(ord[r]>0 && ord[r]<=n && !rank[ord[r]],"invalid permutation");rank[ord[r]]=r+1;}
        for(V x=1;x<=n;x++)for(auto [y,w]:g[x])if(rank[y]>rank[x])up[x].push_back({y,w,port_of(g,y,x)});
        // Merge sorted higher neighbours into each of their lower endpoints.
        // This bounds temporary space by the size of the completed graph.
        vector<Arc> merged;
        auto by_rank=[&](const Arc& a,const Arc& b){return rank[a.v]<rank[b.v];};
        for(V x=1;x<=n;x++)sort(up[x].begin(),up[x].end(),by_rank);
        for(V x:ord){
            auto& a=up[x];size_t m=a.size();
            width=max<V>(width,m);arcs+=m;
            if(m)parent[x]=a.front().v;
            for(size_t i=0;i+1<m;i++){
                auto& dest=up[a[i].v]; size_t l=0;
                merged.clear();merged.reserve(dest.size()+m-i-1);
                for(size_t j=i+1;j<m;j++){
                    Arc via={a[j].v,min(INF,D(a[i].w+a[j].w)),a[j].port};
                    while(l<dest.size() && by_rank(dest[l],via))merged.push_back(dest[l++]);
                    if(l<dest.size() && dest[l].v==via.v){
                        if(dest[l].w<=via.w)via=dest[l];
                        ++l;
                    }
                    merged.push_back(via);
                }
                merged.insert(merged.end(),dest.begin()+l,dest.end());
                dest.swap(merged);
            }
        }
        for(auto it=ord.rbegin();it!=ord.rend();it++){
            V v=*it;depth[v]=depth[parent[v]]+1;
            height=max(height,depth[v]);anc+=depth[v];
        }
    }
};
} // namespace lab
