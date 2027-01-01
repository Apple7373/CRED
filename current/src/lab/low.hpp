#pragma once
#include "hierarchy.hpp"
namespace lab {
// Eliminate current low-degree vertices to exhaustion before taking any
// separator. Ties are FIFO by time of last neighborhood update. This avoids
// greedily consuming a numbered chain from one end. Retain an isolated root.
struct Low {
    vector<V> removed,kept;
    uint64_t fill=0,reduced=0,arcs=0;
    explicit Low(Graph& g,V cutoff){
        check(cutoff>0&&cutoff<=32,"low-degree threshold outside [1,32]");
        vector<deque<pair<V,V>>> bins(cutoff+1);
        V n=g.size()-1;
        vector<V> version(n+1);vector<char> alive(n+1,1);
        auto push=[&](V x){
            size_t d=g[x].size();++version[x];
            if(d&&d<=cutoff)bins[d].emplace_back(x,version[x]);
        };
        for(V v=1;v<=n;v++)push(v);
        while(true){
            V d=1;
            while(d<=cutoff&&bins[d].empty())++d;
            if(d>cutoff)break;
            auto [v,age]=bins[d].front();bins[d].pop_front();
            if(!alive[v]||version[v]!=age)continue;
            if(g[v].size()!=d)throw logic_error("stale degree");
            removed.push_back(v);alive[v]=0;arcs+=d;
            for(auto e:g[v]){
                auto& a=g[e.v];
                auto p=find_if(a.begin(),a.end(),[&](auto f){return f.v==v;});
                if(p==a.end())throw logic_error("missing adjacency");
                *p=a.back();a.pop_back();
                for(auto b:g[v])if(b.v!=e.v){
                    auto it=find_if(a.begin(),a.end(),[&](auto f){return f.v==b.v;});
                    D w=min(INF,e.w+b.w);
                    if(it==a.end()){
                        a.push_back({b.v,w});fill+=e.v<b.v;
                    }else if(w<it->w){it->w=w;reduced+=e.v<b.v;}
                }
                push(e.v);
            }
            vector<Edge>().swap(g[v]);
        }
        for(V v=1;v<=n;v++)if(alive[v]){
            if(!g[v].empty()&&g[v].size()<=cutoff)throw logic_error("incomplete low-degree reduction");
            kept.push_back(v);
        }
        // Compact IDs only for the cut implementation. All measured labels
        // are rebuilt on the original, once-peeled graph and its full order.
        vector<V> id(n+1);
        for(V i=0;i<kept.size();i++)id[kept[i]]=i+1;
        for(V v:kept){
            if(id[v]!=v)g[id[v]]=move(g[v]);
            for(auto& edge:g[id[v]]){
                edge.v=id[edge.v];
                if(!edge.v||edge.w==INF)throw logic_error("invalid reduced edge");
            }
        }
        g.resize(kept.size()+1);
        check(kept.size()+removed.size()==n,"low-degree catalog has wrong size");
    }
    vector<V> order(const vector<V>& upper)const{
        check(upper.size()==kept.size(),"wrong upper permutation");
        auto result=removed;result.reserve(kept.size()+removed.size());
        for(V y:upper)result.push_back(kept.at(y-1));
        return result;
    }
};
inline string low_file(const string& code,unsigned d){return "build/"+code+".low"+to_string(d)+".ord";}
inline vector<V> load_low(const string& code,unsigned d,const Graph& g,V& prefix){
    if(!d){
        prefix=0;
        auto meta=Hierarchy::metadata(code,true,"ct",g.size()-1);
        return Hierarchy::choose_order(g,meta,"ct");
    }
    ifstream f(low_file(code,d),ios::binary);V size;
    f.read((char*)&size,4);f.read((char*)&prefix,4);
    check(bool(f)&&size+1==g.size()&&prefix<=size,"invalid or missing reduced order");
    vector<V> ord(size);f.read((char*)ord.data(),size*4ull);
    check(bool(f)&&f.peek()==EOF,"bad reduced permutation file");
    return ord;
}
} // namespace lab
