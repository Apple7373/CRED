#pragma once
#include "transfer.hpp"
#include "sweep.hpp"
#ifdef __AVX2__
#include <immintrin.h>
#endif

namespace lab::relay {
// Alternative compiler for the exact input to Factor. Portals already
// carry the order of the original elimination. The derived graph is
// temporary and is never needed by a query or object edit.
struct Network {
    const PortalMap& m;
    SweepGraph flow;
    // Symmetric graph of indecomposable edges of each terminal metric.
    struct Neighbors {
        vector<V> offset;
        vector<Edge> arcs;
        span<const Edge> operator[](size_t i)const{
            return span<const Edge>(arcs).subspan(offset[i],offset[i+1]-offset[i]);
        }
    };
    vector<Neighbors> skeleton;
    uint64_t total=0,simple=0;
    static Hierarchy hierarchy(const PortalMap& p){
        vector<V> order(p.overlay.size()-1);iota(order.begin(),order.end(),1);
        return Hierarchy(p.overlay,move(order));
    }
    explicit Network(const PortalMap& map,bool prune=true,bool thin=true)
        :m(map),flow(hierarchy(m),prune),skeleton(m.cells.size()){
        for(V x=1;x<m.cells.size();++x){
            auto& a=m.cells[x];auto& s=skeleton[x];V n=a.port.size();
            for(V i=0;i<n;++i){
                s.offset.push_back(PortalMap::limit(s.arcs.size()));
                for(V j=0;j<n;++j)if(i!=j){
                    D w=a.d(i,j);if(w>=INF)continue;++total;
                    bool drop=false;
                    if(thin)for(V p=0;p<n;p++)if(p!=i&&p!=j&&a.d(i,p)+a.d(p,j)<=w){
                        drop=true;break;
                    }
                    if(!drop)s.arcs.push_back({j,w});
                }
            }
            s.offset.push_back(PortalMap::limit(s.arcs.size()));
            simple+=s.arcs.size();
        }
    }
};

struct Compiler {
    using U=uint64_t;
    using Witness=Transfer::Builder::Witness;
    using Term=Transfer::Term;
    using Row=Transfer::Row;
    struct First {
        D d;V b,i,z;
        bool operator<(const First& w)const{return tie(d,b,i,z)<tie(w.d,w.b,w.i,w.z);}
    };
    struct Product {
        First key;V j;
        bool operator<(const Product& a)const{return key<a.key;}
    };
    struct Work {
        U rows=0,balls=0,selected=0,all=0,touched=0,accept=0,sweep=0,inspected=0;
    } steps;
    const Network& net;
    const PortalMap& m;
    bool bounded;
    vector<V> active,discovered,target,stamp,peak;
    vector<size_t> start;
    vector<D> near,dist;
    vector<Hit> heap;
    vector<First> first,output;
    vector<Product> present;
    vector<vector<Term>> found;
    vector<vector<Witness>> peaklist;
    // The contraction builder stores a record per destination along
    // with witnesses. Keep its public spelling for the optional adapter.
    explicit Compiler(const Network& z,bool bounded=true)
        :net(z),m(z.m),bounded(bounded),stamp(m.cells.size()),start(m.overlay.size(),SIZE_MAX),
        near(m.overlay.size(),INF),first(m.cells.size()){}

    // All prefixes of a shortest path to an endpoint in this ball
    // are in the same closed ball. Equal-distance portals are retained.
    void ball(V x,V cap){
        ++steps.balls;
        auto visit=[&](V v,D d){
            if(d>=near[v])return;
            if(near[v]==INF)discovered.push_back(v);
            near[v]=d;heap.emplace_back(d,v);push_heap(heap.begin(),heap.end(),greater<Hit>());
        };
        for(V v:m.cells[x].port)visit(v,0);
        D end=INF;
        while(!heap.empty()){
            pop_heap(heap.begin(),heap.end(),greater<Hit>());
            auto [d,v]=heap.back();heap.pop_back();
            if(d>end)break;
            if(d!=near[v])continue;
            active.push_back(v);
            for(auto e:m.rev[v])if(e.cell!=x&&!stamp[e.cell]){
                stamp[e.cell]=1;target.push_back(e.cell);
                if(target.size()>cap)end=d;
            }
            if(d<end)for(auto e:m.overlay[v])visit(e.v,d+e.w);
        }
        heap.clear();for(V v:discovered)near[v]=INF;
        steps.touched+=discovered.size();discovered.clear();
        for(V z:target)stamp[z]=0;
        target.clear();sort(active.begin(),active.end());
    }
    static inline void upwards(D* __restrict__ to,const D* __restrict__ from,D w,V n){
        for(V j=0;j<n;++j)to[j]=min(to[j],from[j]+w);
    }
    static inline void downwards(D* __restrict__ to,V* __restrict__ p,
        const D* __restrict__ from,const V* __restrict__ q,D w,V n){
        for(V j=0;j<n;++j){
            D value=from[j]+w;
            bool win=(value<to[j])|((value==to[j])&(q[j]>p[j]));
            to[j]=min(to[j],value);p[j]=win?q[j]:p[j];
        }
    }
    void propagate(V x,V width){
        if(active.size()>SIZE_MAX/width)throw length_error("relay geometry too large");
        size_t total=active.size()*width;
        dist.assign(total,INF);peak.resize(total);
        size_t pos=0;
        for(V v:active){start[v]=pos;pos+=width;}
        auto& a=m.cells[x];
        for(V i=0;i<a.port.size();i++)dist[start[a.port[i]]+i]=0;
        // A rising path has its peak at the current vertex. No witness
        // is needed before the decreasing pass, including in ties.
        for(V v:active){
            size_t u=start[v];auto src=dist.data()+u;auto end=src+width;
            if(find_if(src,end,[](D v){return v<INF;})==end)continue;
            for(auto e:net.flow.up(v))if(auto off=start[e.v];off!=SIZE_MAX){
                upwards(dist.data()+off,src,e.w,width);++steps.sweep;
            }
        }
        for(auto it=active.rbegin();it!=active.rend();++it){
            V v=*it;size_t u=start[v];
            auto to=dist.data()+u;auto dst=peak.data()+u;fill_n(dst,width,v);
            for(auto e:net.flow.up(v))if(auto off=start[e.v];off!=SIZE_MAX){
                downwards(to,dst,dist.data()+off,peak.data()+off,e.w,width);++steps.sweep;
            }
        }
    }
    // The first pair of a target is always irreducible. Ordering
    // equal minima by (portal,source index,cell) exactly reproduces
    // even the partial row at the first capacity tie in Transfer.
    First rank_targets(V x,V n,V cap){
        constexpr First end{INF,0,0,0};
        for(V v:active){
            auto p=dist.data()+start[v];
            V i=V(min_element(p,p+n)-p);D d=p[i];
            if(d==INF)continue;
            for(auto e:m.rev[v])if(V z=e.cell;z!=x){
                First q{d,v,i,z};
                if(!stamp[z]){first[z]=q;target.push_back(z);stamp[z]=1;}
                else if(q<first[z])first[z]=q;
            }
        }
        output.clear();
        for(auto z:target){stamp[z]=0;output.push_back(first[z]);}
        target.clear();
        First stop=end;
        if(output.size()>cap){
            auto it=output.begin()+cap;
            nth_element(output.begin(),it,output.end());
            stop=*it;output.resize(cap);
        }
        sort(output.begin(),output.end());
        return stop;
    }
    // Remove i iff some other port of its own metric can replace it.
    // Testing indecomposable neighbors alone suffices in each metric.
    template<bool Vector>void sparse_pairs(V x,V y,const First& stop){
        auto& a=m.cells[x];auto& b=m.cells[y];
        V n=a.port.size();auto& A=net.skeleton[x];auto& B=net.skeleton[y];
        present.clear();
        for(V j=0;j<b.port.size();++j){
            V v=b.port[j];size_t off=start[v];if(off==SIZE_MAX)continue;
            const D* p=dist.data()+off;
            auto left=[&](V i){
                for(auto e:A[i])if(p[e.v]+e.w<=p[i])return;
                First key{p[i],v,i,y};if(!(key<stop))return;
                present.push_back({key,j});
            };
            if constexpr(Vector){
#if defined(__AVX2__) && !defined(LAB_RELAY_SCALAR)
                // Distances are padded to eight lanes. The destination
                // exclusion is identical to a minimum over other columns.
                for(V t=0;t<n;t+=8){
                    __m256i values=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(p+t));
                    auto mask=_mm256_cmpgt_epi32(_mm256_set1_epi32(int(min(INF,stop.d+1))),values);
                    if(_mm256_testz_si256(mask,mask))continue;
                    for(auto e:B[j]){
                        auto where=start[b.port[e.v]];if(where==SIZE_MAX)continue;
                        auto q=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(dist.data()+where+t));
                        auto sum=_mm256_add_epi32(q,_mm256_set1_epi32(int(e.w)));
                        // On the selected ball the triangle inequality
                        // ensures that an alternative cannot be cheaper.
                        mask=_mm256_andnot_si256(_mm256_cmpeq_epi32(sum,values),mask);
                    }
                    V bits=V(_mm256_movemask_ps(_mm256_castsi256_ps(mask)));
                    for(;bits;bits&=bits-1)left(t+countr_zero(bits));
                }
                continue;
#endif
            }
            for(V i=0;i<n;++i)if(p[i]<INF&&p[i]<=stop.d){
                bool drop=false;
                for(auto e:B[j]){
                    auto pos=start[b.port[e.v]];
                    if(pos!=SIZE_MAX&&dist[pos+i]+e.w<=p[i]){drop=true;break;}
                }
                if(!drop)left(i);
            }
        }
        sort(present.begin(),present.end());
    }
    template<bool Trace=true,bool Vector=true> void construct(V x,Row& out,V cap){
        V n=m.cells[x].port.size();if(!n)return;
        ++steps.rows;steps.all+=net.flow.n;active.clear();
        if(bounded&&uint64_t(cap)+2<m.cells.size())ball(x,cap);
        else {active.resize(net.flow.n);iota(active.begin(),active.end(),1);}
        steps.selected+=active.size();
        V width=n;
#if defined(__AVX2__) && !defined(LAB_RELAY_SCALAR)
        if constexpr(Vector)width=(n+7)&~7u;
#endif
        propagate(x,width);
        auto stop=rank_targets(x,n,cap);out.stop=stop.d;
        out.settled=U(n)*active.size();
        found.resize(output.size());if constexpr(Trace)peaklist.resize(output.size());
        out.targets.reserve(output.size());
        for(size_t k=0;k<output.size();k++){
            auto first=output[k];V y=first.z;
            out.cartesian+=U(n)*m.cells[y].port.size();
            sparse_pairs<Vector>(x,y,stop);
            if(present.empty()||present.front().key.d!=first.d)
                throw logic_error("missing terminal in relay compiler");
            auto& v=found[k];v.clear();v.reserve(present.size());
            if constexpr(Trace){peaklist[k].clear();peaklist[k].reserve(present.size());}
            for(auto& item:present){
                auto [d,b,i,z]=item.key;
                v.push_back({d,uint16_t(i),uint16_t(item.j)});
                if constexpr(Trace){
                    V h=peak[start[b]+i];size_t p=start[h];D left=p==SIZE_MAX?INF:dist[p+i];
                    if(left>d||h<max(b,m.cells[x].port[i]))throw logic_error("bad relay peak");
                    peaklist[k].push_back({h,left});
                }
            }
            out.pairs.insert(out.pairs.end(),v.begin(),v.end());
            out.targets.push_back({y,first.d,PortalMap::limit(out.pairs.size())});
        }
        for(V v:active)start[v]=SIZE_MAX;
        steps.inspected+=out.cartesian;steps.accept+=out.pairs.size();
        out.survive=out.pairs.size();
    }
};
} // namespace lab::relay
