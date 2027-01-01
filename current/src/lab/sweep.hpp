#pragma once
#include "hierarchy.hpp"
#include <span>
namespace lab {
// A shortest-path-preserving up-then-down graph. All adjacency rows use
// ranks 1..n. Labels inside the answers always use the original site ID.
// "external" is optional, keyed by the low endpoint's ORIGINAL ID. It lets
// us certify a published hierarchy and then use exactly its edge set.
struct SweepGraph {
    using U=uint64_t;
    V n;
    vector<V> vertex,rank;
    struct Header { V first,split; };
    vector<Header> range;
    vector<Edge> neighbors;
    U full=0,required=0,accepted=0,optional=0,loose=0;
    explicit SweepGraph(const Hierarchy& h,bool prune=true,const Graph* external=nullptr):
        n(h.ord.size()),vertex(n+1),rank(h.rank),range(n+2){
        if(external)check(external->size()==size_t(n)+1,"unexpected external size");
        for(V r=1;r<=n;++r)vertex[r]=h.ord[r-1];
        Graph chosen(n+1);
        vector<vector<D>> global(n+1);
        vector<D> offered;
        vector<V> start(n+1);
        // For each upward star, its higher endpoints form a clique in the
        // filled graph. Process the higher stars first so each chord already
        // carries its global metric value in the scratch array.
        for(V r=n;r;r--){
            V x=vertex[r];auto& a=h.up[x];
            auto& d=global[x];V m=a.size();full+=m;
            d.resize(m);vector<D> via(m,INF);
            if(external){
                offered.assign(m,INF);
                for(auto e:external->at(x)){
                    if(!e.v||e.v>n||!e.w||e.w>=INF||rank[e.v]<=r)throw invalid_argument("bad external arc");
                    auto it=lower_bound(a.begin(),a.end(),e.v,[&](auto edge,V id){return rank[edge.v]<rank[id];});
                    if(it==a.end()||it->v!=e.v||offered[it-a.begin()]!=INF)
                        throw invalid_argument("external arc is absent from fill or duplicated");
                    offered[it-a.begin()]=e.w;
                }
            }
            for(V i=0;i<m;++i){
                V p=a[i].v;auto& b=h.up[p];size_t z=0;
                for(V j=i+1;j<m;++j){
                    while(z<b.size()&&rank[b[z].v]<rank[a[j].v])++z;
                    if(z==b.size()||b[z].v!=a[j].v)throw logic_error("missing clique entry");
                    D w=global[p][z];
                    via[i]=min(via[i],a[j].w+w);via[j]=min(via[j],a[i].w+w);
                }
            }
            for(V i=0;i<m;++i){
                auto e=a[i];d[i]=min(e.w,via[i]);
                bool need=e.w<via[i];
                required+=need;
                D w=external?offered[i]:prune&&!need?INF:e.w;
                if((need&&w!=e.w)||w<d[i])throw invalid_argument("insufficient up-down graph");
                if(w==INF)continue;
                V s=rank[e.v];
                if(accepted>=UINT32_MAX/2u)throw overflow_error("sweep edge capacity");
                chosen[r].push_back({s,w});++start[s];++accepted;
                optional+=!need;loose+=w>d[i];
            }
        }
        vector<vector<D>>().swap(global);
        V offset=0;
        for(V r=1;r<=n;++r){
            range[r].first=offset;
            offset+=V(chosen[r].size());range[r].split=offset;
            V after=offset+start[r];start[r]=offset;offset=after;
        }
        range[n+1]={offset,offset};neighbors.resize(offset);
        for(V r=1;r<=n;++r){
            V pos=range[r].first;
            for(auto e:chosen[r]){
                neighbors[pos++]=e;neighbors[start[e.v]++]={r,e.w};
            }
        }
    }
    span<const Edge> out(V v)const{
        auto s=span<const Edge>(neighbors);
        return s.subspan(range[v].first,range[v+1].first-range[v].first);
    }
    span<const Edge> up(V v)const{
        return out(v).first(range[v].split-range[v].first);
    }
    span<const Edge> down(V v)const{
        return out(v).subspan(range[v].split-range[v].first);
    }
    size_t bytes()const{return sizeof(*this)+(vertex.capacity()+rank.capacity())*sizeof(V)+
               neighbors.capacity()*sizeof(Edge)+range.capacity()*sizeof(Header);}
};
// A fixed-universe sparse set. pop() descends one branch. Updating an
// already nonempty word cannot change the next-level summary.
struct RankQueue {
    using U=uint64_t;
    array<vector<U>,6> part;
    unsigned height=0;
    explicit RankQueue(V maximum){
        size_t n=size_t(maximum)+1;
        do{
            n=(n+63)/64;
            part.at(height++).resize(n);
        }while(n>1);
    }
    bool empty()const{return !part[height-1][0];}
    void enqueue(V x){
        for(unsigned i=0;i<height;++i,x>>=6){
            U& w=part[i][x>>6];U old=w;
            w|=U(1)<<(x&63);
            if(old)break;
        }
    }
    template<bool Highest>V pop(){
        if(empty())throw logic_error("empty rank queue");
        V p=0;
        for(unsigned i=height;i--;){
            U h=part[i][p];
            p=(p<<6)+V(Highest?63-countl_zero(h):countr_zero(h));
        }
        for(unsigned i=0,x=p;i<height;++i,x>>=6){
            U& w=part[i][x>>6];w&=~(U(1)<<(x&63));
            if(w)break;
        }
        return p;
    }
    size_t extra()const{size_t n=0;for(auto& a:part)n+=a.capacity()*8;return n;}
};
using SweepKey=uint64_t;
constexpr SweepKey NO_SITE=SweepKey(INF)<<32;
inline SweepKey site_key(V id,D d){return SweepKey(d)<<32|id;}
inline D site_distance(SweepKey k){return D(k>>32);}
inline SweepKey along(SweepKey k,D weight){
    // Both operands have at most 31 significant distance bits.
    return min(NO_SITE,k+(SweepKey(weight)<<32));
}
// Mutable storage interface for maintenance: only ranks passed to enumerate,
// last, erase, insert and append. A visitor returns true to stop that row.
struct RankRows {
    V k;
    vector<SweepKey> cells;
    vector<V> length;
    RankRows(V n,V size):k(size),length(size_t(n)+1){
        check(k&&length.size()<=cells.max_size()/k,"invalid rank table");
        cells.resize(length.size()*k);
    }
    SweepKey* line(V v){return cells.data()+size_t(v)*k;}
    const SweepKey* line(V v)const{return cells.data()+size_t(v)*k;}
    template<class F>void enumerate(V v,F&& f)const{
        auto a=line(v);
        for(V i=0;i<length[v];++i)if(f(a[i]))break;
    }
    SweepKey last(V v)const{return length[v]==k?line(v)[k-1]:NO_SITE;}
    bool erase(V v,V id){
        auto a=line(v);V end=length[v];
        for(V i=0;i<end;++i)if(V(a[i])==id){
            for(V j=i+1;j<end;++j)a[j-1]=a[j];
            --length[v];return true;
        }
        return false;
    }
    void insert(V v,SweepKey val){
        auto a=line(v);V& m=length[v];
        m+=m<k;V j=m-1;
        while(j&&a[j-1]>val){a[j]=a[j-1];--j;}
        a[j]=val;
    }
    void append(V v,SweepKey val){
        auto a=line(v);auto& count=length[v];
        if(count>=k||(count&&a[count-1]>=val))throw logic_error("invalid repaired key");
        a[count++]=val;
    }
    size_t bytes()const{return sizeof(*this)+cells.capacity()*8+length.capacity()*4;}
    // Two directional passes, deduplicating by original ID. Buffers are
    // temporary and no adjacency-dependent data remains in an answer row.
#ifdef LAB_EPOCH
    // A coarser skeleton can be seeded with many distinct original IDs
    // at one boundary. Input rows then already contain local contributions.
    void initialize(const SweepGraph& g,const vector<V>& ids,V universe=0){
        vector<unsigned char> taken(size_t(max(g.n,universe))+1);
#else
    void initialize(const SweepGraph& g,const vector<V>& ids){
        vector<unsigned char> taken(size_t(g.n)+1);
#endif
        vector<SweepKey> scratch(k);
        for(V x:ids){
            check(x&&x<=g.n&&!length[g.rank[x]],"bad initial candidate");
            append(g.rank[x],site_key(x,0));
        }
        auto merge=[&](V v,Edge e){
            V w=e.v,count=0,source=0,target=0;
            if(!length[w])return;
            auto a=line(v),b=line(w);
            if(along(b[0],e.w)>=last(v))return;
            while(count<k&&(target<length[v]||source<length[w])){
                auto x=target<length[v]?a[target]:NO_SITE;
                auto y=source<length[w]?along(b[source],e.w):NO_SITE;
                if(x==NO_SITE&&y==NO_SITE)break;
                auto z=x<=y?(++target,x):(++source,y);
                if(!taken[V(z)]){scratch[count++]=z;taken[V(z)]=1;}
            }
            for(V i=0;i<count;++i){taken[V(scratch[i])]=0;a[i]=scratch[i];}
            length[v]=count;
        };
        for(V x=1;x<=g.n;++x)for(auto e:g.down(x))merge(x,e);
        for(V x=g.n;x;--x)for(auto e:g.up(x))merge(x,e);
    }
};
} // namespace lab
