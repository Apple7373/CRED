#pragma once
#include "base.hpp"
// One Dijkstra search per original-network crossing endpoint. The forward
// pass propagates the set of selected real vertices on some shortest path.
// The reverse pass reconstructs the full interval of selected demands.
// These are complementary quantifiers, not a choice of one predecessor.
namespace lab::witness_flow {
using U=uint64_t;
using List=vector<V>;
struct Palette{
    V width=0,count=0;
    vector<U> values;
    U joins=0,pivots=0,unique=0,coalesced=0,peak=0;
    void start(V n){
        count=n;width=(n+63ull)/64;
        values.clear();values.resize(width);
    }
    V reserve(){
        V p=values.size();
        if(values.size()+width>UINT32_MAX)throw overflow_error("palette width");
        values.resize(p+width);++unique;
        peak=max<U>(peak,values.size());
        return p;
    }
    bool has(V i,V k)const{
        return values[i+(k>>6)]>>(k&63)&1u;
    }
    V add(V i,V k){
        if(k>=count||has(i,k))throw logic_error("vertex occurs twice on positive path");
        V out=reserve();
        copy_n(values.data()+i,width,values.data()+out);
        values[out+(k>>6)]|=U(1)<<(k&63);
        ++pivots;return out;
    }
    V unite(V i,V j){
        if(!i||i==j)return j;
        if(!j)return i;
        ++joins;
        U di=0,dj=0;
        for(V k=0;k<width;++k){
            U a=values[i+k],b=values[j+k];
            di|=a&~b;dj|=b&~a;
        }
        if(!di||!dj){++coalesced;return di?i:j;}
        V out=reserve();
        for(V k=0;k<width;++k)values[out+k]=values[i+k]|values[j+k];
        return out;
    }
};
struct Sweep{
    static constexpr U missing=UINT64_MAX;
    using Point=pair<U,V>;
    V n;
    vector<U> dist,mask;
    List path,pivot,settled,found;
    array<vector<Point>,65> buckets;
    U last=0,waiting=0,visits=0,passes=0,ties=0;
    Palette colors;
    explicit Sweep(V n):n(n),dist(size_t(n)+1,missing),mask(size_t(n)+1),path(size_t(n)+1),pivot(size_t(n)+1){}
    void push(U d,V v){buckets[bit_width(d^last)].emplace_back(d,v);++waiting;}
    Point pop(){
        auto& at=buckets[0];
        if(at.empty()){
            V b=1;while(b<buckets.size()&&buckets[b].empty())++b;
            if(b==buckets.size())throw logic_error("empty radix bin");
            auto& row=buckets[b];last=min_element(row.begin(),row.end())->first;
            for(auto [d,x]:row)buckets[bit_width(last^d)].emplace_back(d,x);
            row.clear();
        }
        auto v=at.back();at.pop_back();--waiting;
        return v;
    }
    void assign(const List& names){
        for(V k=0;k<names.size();++k){
            V h=names[k];
            if(!h||h>n||pivot[h])throw logic_error("duplicate or unknown pivot");
            pivot[h]=k+1;
        }
    }
    void release(const List& names){for(V h:names)pivot[h]=0;}
    // Process a whole equal-distance layer at H. Tentative vertices outside
    // the layer must never be treated as settled in a membership lookup.
    D run(const Graph& graph,V s,V H,V columns){
        if(!s||s>n||!H||graph.size()!=size_t(n)+1)throw invalid_argument("sweep arguments");
        for(V v:found)dist[v]=missing;
        found.clear();settled.clear();
        for(auto& row:buckets)row.clear();
        last=waiting=0;colors.start(columns);
        dist[s]=0;path[s]=0;found.push_back(s);push(0,s);U end=missing;
        while(waiting){
            auto [d,u]=pop();if(d>end)break;
            if(dist[u]!=d)continue;
            if(d>=INF)throw overflow_error("network path outside distance domain");
            settled.push_back(u);
            if(settled.size()==H)end=d;
            auto p=path[u];
            if(V k=pivot[u])path[u]=p=colors.add(p,k-1);
            if(d==end)continue; // positive edges cannot stay in this layer
            for(auto [v,w]:graph[u]){
                U next=d+w;
                if(next>dist[v])continue;
                if(next==dist[v]){
                    ++ties;path[v]=colors.unite(path[v],p);
                }else{
                    if(dist[v]==missing)found.push_back(v);
                    dist[v]=next;path[v]=p;push(next,v);
                }
            }
        }
        visits+=settled.size();
        return end==missing?INF:D(end);
    }
    D radius(V H)const{return H>settled.size()?INF:D(dist[settled.at(H-1)]);}
    bool contains(V y,V index)const{return colors.has(path[y],index);}
    template<class F>void reverse(const Graph& graph,const List& wanted,F emit){
        for(V first=0;first<wanted.size();first+=64){
            ++passes;
            V end=min<V>(64,wanted.size()-first);
            for(V j=0;j<end;++j)mask[wanted[first+j]]|=U(1)<<j;
            for(auto it=settled.rbegin();it!=settled.rend();++it){
                V u=*it;U bits=mask[u];if(!bits)continue;
                mask[u]=0;
                for(U copy=bits;copy;copy&=copy-1)emit(first+countr_zero(copy),u);
                for(auto [v,w]:graph[u])if(w<=dist[u]&&dist[v]==dist[u]-w)mask[v]|=bits;
            }
        }
    }
};
struct Row{
    List ports,hubs;
    vector<array<D,2>> radius;
    vector<D> price;
    V position(V h)const{
        auto q=lower_bound(hubs.begin(),hubs.end(),h);
        if(q==hubs.end()||*q!=h)throw logic_error("unassigned hub");
        return V(q-hubs.begin());
    }
    void prepare(){
        sort(hubs.begin(),hubs.end());hubs.erase(unique(hubs.begin(),hubs.end()),hubs.end());
        radius.resize(ports.size());price.resize(ports.size()*hubs.size(),INF);
    }
    // All writers prove the very same exact original distance. A sender
    // can fill a receiver even beyond that receiver's own radius.
    void put(V at,V k,D value){
        if(value>=INF||at>=ports.size()||k>=hubs.size())throw logic_error("invalid price");
        auto& word=price[size_t(at)*hubs.size()+k];
        atomic_ref<D> slot(word);
        D seen=slot.load(memory_order_relaxed);
        if(seen==INF&&slot.compare_exchange_strong(seen,value,memory_order_relaxed))return;
        if(seen!=value)throw logic_error("inconsistent witness price");
    }
    D get(V at,V k)const{return price.at(size_t(at)*hubs.size()+k);}
};
inline constexpr V magic=0x57464c31;
struct CostFile{
    static void write(string path,V n,const vector<Row>& rows){
        ofstream f(path,ios::binary);
        auto put=[&](V v){f.write((char*)&v,4);};
        put(magic);put(n);put(rows.size()-1);put(52000);put(84000);
        for(V i=1;i<rows.size();++i){
            auto& a=rows[i];
            put(a.ports.size());put(a.hubs.size());
            for(V x:a.hubs)put(x);
            for(V j=0;j<a.ports.size();++j){
                put(a.ports[j]);put(a.radius[j][0]);put(a.radius[j][1]);
                if(!a.hubs.empty())f.write((char*)(a.price.data()+size_t(j)*a.hubs.size()),a.hubs.size()*4);
            }
        }
        f.close();if(!f)throw runtime_error("cannot write flow prices");
    }
    static vector<Row> read(string path,V n,V cells){
        ifstream f(path,ios::binary);
        auto next=[&](){V v;f.read((char*)&v,4);if(!f)throw runtime_error("truncated flow prices");return v;};
        if(next()!=magic||next()!=n||next()!=cells||next()!=52000||next()!=84000)
            throw runtime_error("flow price header");
        vector<Row> out(cells+1);U total=0;
        for(V i=1;i<=cells;++i){
            V p=next(),m=next();total+=p;
            if(total>n||m>n||p>=65536)throw runtime_error("oversized flow row");
            auto& a=out[i];a.hubs.resize(m);a.ports.resize(p);
            V prev=0;
            for(auto& v:a.hubs){v=next();if(v<=prev||v>n)throw runtime_error("flow hub order");prev=v;}
            a.prepare();prev=0;
            for(V j=0;j<p;++j){
                V v=next(),l=next(),h=next();
                if(v<=prev||v>n||!l||l>h||h>INF)throw runtime_error("flow port");
                prev=a.ports[j]=v;a.radius[j]={l,h};
                if(m){
                    D* dest=a.price.data()+size_t(j)*m;
                    f.read((char*)dest,4*m);
                    if(!f||*max_element(dest,dest+m)>INF)throw runtime_error("invalid flow prices");
                }
            }
        }
        if(f.peek()!=EOF)throw runtime_error("trailing flow prices");
        return out;
    }
};
} // lab::witness_flow
