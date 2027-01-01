#pragma once
#include "fast_index.hpp"
#ifdef LAB_LINEAGE
#include "lineage_query.hpp"
#endif
#ifdef LAB_POCKETS
#include "pockets.hpp"
#endif
#ifdef LAB_NORMAL_BATCH
#include "normal_sort.hpp"
#endif

namespace lab {
#ifdef LAB_COVER_ROUTING
struct PackedTier;
namespace density {
struct Router;
inline V first(const Router&,V,V,V);
template<bool Track> inline Answer rescue(Router&,PackedTier&,V,V);
}
#endif
// A direct registration per enabled resolution. The first object lives in
// the cell header, with a fixed spill interval reserved for every other
// possible original position (including pendant trees, not just core roots).
// All links are offsets or pointers into frozen geometry. No mutable local
// rankings and no allocation on update. The complete far layer is mandatory.
struct PackedTier {
    using U=uint64_t;
    struct alignas(64) Address {
        V x=0;D shift=0;
#ifdef LAB_PIVOTS
        // This research reader only builds one resolution. The other
        // three slots are available for pointers into a static correction.
        V cell[1]{},arm[1]{},pos[1]{};
        D initial=0,expanded=0;
        V start=0,end=0;
#else
        V cell[4]{},arm[4]{},pos[4]{};
#endif
#ifdef LAB_SPAN_ROWS
        // Use the eight padding bytes. No extra object loads on the update path.
        uint8_t source_group[4]{},target_group[4]{};
#elif defined(LAB_LANE_ROWS)
        V aligned_row[2]{};
#elif defined(LAB_REGISTRATION_WINDOW)
        // Inverse of the edit-order array held by a scheduled reader.
        V ordinal=0;
#elif defined(LAB_FRONTIER)
        // Hints are valid only when the ID at this heap position matches.
        V retained=0;
#ifdef LAB_RESIDENCE
        V local_depth=0;
#endif
#ifdef LAB_BELLMAN
        D certificate=0;
#endif
#ifdef LAB_CONTOUR
        D chart=0; // H-neighborhood height, excluding pendant offset
#endif
#endif
    };
    struct Item {const D* vec=nullptr;V id=0;D shift=0;};
    struct Header {
        Item first;
        Item* more=nullptr;
        V n=0,capacity=0;
        Item& item(V p){return p==1?first:more[p-2];}
    };
    struct Level {
        vector<Header> cell;
        vector<Item> pool;
    };
    struct Traces {
        size_t tried=0,hit=0,wide=0,far=0,reads=0,live=0,terms=0,local=0;
#ifdef LAB_RESIDENCE
        size_t visits=0,resident=0;
#endif
#ifdef LAB_PORT_HEIGHT
        size_t evaluated=0;
#endif
#ifdef LAB_DEST_LAYOUT
        size_t observed=0,theoretical=0;
#endif
    } log;
    const Core& c;
    const FastMap& f;
    const LiftMaps& maps;
    vector<Address> address;
    Level tier[4];
    array<V,4> enabled{};
    V layers=0,posts=0;
    vector<D> meet;
#ifdef LAB_DECODED
    // A derived single-reader benchmark may supply a temporary decoded
    // source row. The pointer is private to this table, never to geometry.
    D* local_source[4]{};
#endif
    unique_ptr<DeltaRank> prefix;
    unsigned mode=0;
#ifdef LAB_FRONTIER
    bool save_partial=false;
#endif
#ifdef LAB_COVER_ROUTING
    density::Router* router=nullptr; // borrowed from the mutable object set
#endif
#ifdef LAB_POCKETS
    const PocketMetric* pockets=nullptr;
#endif

#ifdef LAB_PORT_HEIGHT
    V height_kind=0;
#endif
#ifdef LAB_BELLMAN
    bool certified=false;
    void install_gate(const vector<D>& cut){
        check(layers==1&&enabled[0]==0&&cut.size()==maps.maps[0]->node.size(),"single level proof required");
        for(V id=1;id<address.size();++id){
            auto& p=address[id];p.certificate=min(INF,p.shift+cut[p.x]);
        }
        certified=true;
    }
#endif
    PackedTier(const Core& c,const FastMap& f,const vector<V>& init,V mask=15,unsigned mode=0)
      :c(c),f(f),maps(f.store),address(c.id.size()),meet(maps.far->in.size(),INF),mode(mode){
        check((mask&1)&&maps.maps.size()<=4&&!maps.maps.empty(),"incomplete packed levels");
#ifdef LAB_PIVOTS
        check(maps.maps.size()==1&&mask==1,"pivots require one enabled resolution");
#endif
        for(V i=1;i<c.id.size();++i){address[i].x=c.id[i];address[i].shift=c.offset[i];}
#ifdef LAB_PORT_HEIGHT
        auto& base=*maps.maps[0];
        check(maps.maps.size()==1&&base.cells[0].trace>=1&&base.cells[0].trace<=4,"invalid normalized geometry");
        height_kind=base.cells[0].trace-1;
        if(height_kind)for(V y=1;y<c.id.size();++y){
            auto& p=address[y];U s=U(p.shift)+INF-base.arm[base.node[p.x].arm-1];
            if(s>=INF)throw overflow_error("pendant plus nearest portal out of range");
            p.shift=D(s);
        }
#endif
        for(V t=0;t<maps.maps.size();++t)if(mask&(1u<<t)){
#ifdef LAB_AXIS_GUARDED
            // A single compiled physical boundary may supply virtual terms.
            // query_level accepts only value<gate. If this cannot yield k,
            // complete() uses the original port prefix and full hub labels.
            check(maps.rows.size()==1&&maps.lift[t].rect.empty()&&!maps.rows[t]->symbolic_bytes,
                  "guarded test requires one dense level");
#else
            check(maps.lift[t].rect.empty()&&!maps.rows[t]->symbolic_bytes&&!maps.rows[t]->guarded,
                  "packed levels require dense unguarded columns");
#endif
            enabled[layers++]=t;
            auto& z=tier[t];auto& m=*maps.maps[t];
            z.cell.resize(m.cells.size());
            for(V i=1;i<c.id.size();++i){
                auto& p=address[i];auto& r=m.node[p.x];
                p.cell[t]=r.cell;p.arm[t]=r.arm;++z.cell[r.cell].capacity;
#ifdef LAB_RESIDENCE
                p.local_depth=r.depth;
#endif
            }
            size_t slots=0;
            for(auto& a:z.cell)if(a.capacity)slots+=a.capacity-1;
            z.pool.resize(slots);slots=0;
            for(auto& a:z.cell)if(a.capacity>1){
                a.more=z.pool.data()+slots;slots+=a.capacity-1;
            }
        }
        if(f.ordered)prefix=make_unique<DeltaRank>(*f.ordered,vector<V>{});
        for(auto v:init)change('i',v);
    }
    PackedTier(const PackedTier&)=delete;
    PackedTier& operator=(const PackedTier&)=delete;
    void prepare(V k){if(!k)throw invalid_argument("positive k required");}
    static V pick(const LiftMaps& m,size_t live,V k){
        for(V t=m.rows.size()-1;t>0;t--)if(double(live)*m.rows[t]->cap>=3.*k*(m.maps[t]->cells.size()-1))return t;
        return 0;
    }
    V choose(V k)const{
#ifdef LAB_COVER_ROUTING
        if(router)return density::first(*router,V(address.size()-1),posts,k);
#endif
        for(V j=layers-1;j>0;--j){
            V t=enabled[j];
            if(double(posts)*maps.rows[t]->cap>=3.*k*(maps.maps[t]->cells.size()-1))return j;
        }
        return 0;
    }
    bool use_prefix(V k)const{
        return prefix&&double(posts)*prefix->m.length>=1.25*double(k)*prefix->m.n;
    }
    void change(char op,V id){
        if(!id||id>=address.size()||(op!='i'&&op!='d'))throw invalid_argument("invalid event");
        auto& r=address[id];
        if(bool(r.pos[0])==(op=='i'))throw logic_error("invalid membership transition");
        Header* dest[4];
        for(V j=0;j<layers;++j){
            V t=enabled[j];
            auto u=dest[j]=&tier[t].cell[r.cell[t]];
            __builtin_prefetch(u,1,2);
        }
        if(prefix)prefix->change(op,id);
        if(op=='i'){
            for(V j=0;j<layers;++j){
                auto& z=*dest[j];V t=enabled[j];
                auto data=maps.maps[t]->arm.data();
                r.pos[t]=++z.n;
                z.item(z.n)={data?data+r.arm[t]:nullptr,id,r.shift};
            }
            ++posts;
        }else{
            for(V j=0;j<layers;++j){
                auto& z=*dest[j];V t=enabled[j],p=r.pos[t];
                if(p!=z.n){
                    auto& w=z.item(p);w=z.item(z.n);address[w.id].pos[t]=p;
                }
                --z.n;r.pos[t]=0;
            }
            --posts;
        }
    }
    D tree(V a,V b)const{
#ifdef LAB_POCKETS
        if(pockets)return pockets->same(c,a,b);
#endif
        D both=c.offset[a]+c.offset[b];
        while(a!=b){if(c.offset[a]>c.offset[b])a=c.par[a];else b=c.par[b];}
        return both-2*c.offset[a];
    }
    U inside(V t,V q,const D* u,const Item& z)const{
#ifdef LAB_LINEAGE
        auto& loc=address[q];auto& map=*maps.maps[t];auto& home=map.cells[loc.cell[t]];
        if(V width=home.trace){
#ifndef LAB_RESIDENCE
            if(u==z.vec)return tree(q,z.id);
#endif
            V h=V(home.port.size()),common=0;
#ifdef LAB_REUSED_PATHS
            if(width!=lineage::adjacent && (width>>31)){
                V a=u[-1],b=z.vec[-1];
                if(a==UINT32_MAX||b==UINT32_MAX)
                    return U(lineage::span(u,z.vec,h,0))+loc.shift+z.shift;
                // Both are interiors in the fine cell. Consequently they
                // also belong to one cell at the designated coarser level.
                const D* base=maps.maps[(width>>30)&1u]->arm.data();
                V p=width&65535u,w=(width>>16)&8191u;
                const D* x=base+a;const D* y=base+b;
                V count=lineage::shared(x+p,y+p,w);
                D d;
                if(width&(1u<<29)){
                    // Distances run backwards. The first discarded ancestor
                    // is next to the base pointer, not at the far end.
                    V gap=u[-2];
                    d=min(lineage::span(x-gap,y-gap,0,count-gap),lineage::span(u,z.vec,h,0));
                }else d=lineage::span(x,y,p,count);
                return U(d)+loc.shift+z.shift;
            }
#endif
            if(width==lineage::adjacent){
                V xx=loc.x,yy=address[z.id].x;
                if(map.node[xx].depth&&map.node[yy].depth)
                    common=f.ancestors.shared(xx,yy)-(maps.maps[0]->node[xx].depth-map.node[xx].depth);
            }else common=lineage::shared(u+h,z.vec+h,width);
#ifdef LAB_PORT_HEIGHT
            if(height_kind){
                D correction=(INF-u[-1])+(INF-z.vec[-1]);
                D best=INF;auto a=u-(common+1);auto w=z.vec-(common+1);
                for(size_t i=0;i<size_t(common)+h+1;++i)best=min(best,D(a[i]+w[i]+correction));
                return U(best)+loc.shift+z.shift-correction;
            }
#endif
#ifdef LAB_RESIDENCE
            // Both local and endpoint distance sums are actual walks.
            // With positive weights the core distance vanishes exactly
            // on the diagonal, including for two different physical copies.
            D d=lineage::span(u,z.vec,h,common);
            if(!d)return tree(q,z.id);
            return U(d)+loc.shift+z.shift;
#else
            return U(lineage::span(u,z.vec,h,common))+loc.shift+z.shift;
#endif
        }
#endif
        auto& r=address[q];V x=r.x,y=address[z.id].x;
        if(x==y)return tree(q,z.id);
        auto& m=*maps.maps[t];auto& g=*maps.maps[0];
        auto& a=m.node[x];auto& b=m.node[y];D best=INF;
        if(a.depth&&b.depth){
            V lost=g.node[x].depth-a.depth;
            V common=f.ancestors.shared(x,y);
            if(common<=lost)throw logic_error("bad packed local depth");
            auto p=g.local.data()+a.local;auto w=g.local.data()+b.local;
            for(V i=0;i<common-lost;i++)best=min(best,p[i]+w[i]);
        }
        for(V l=0;l<m.cells[a.cell].port.size();++l)best=min(best,u[l]+z.vec[l]);
        return U(best)+r.shift+z.shift;
    }
    // Complete rank-independent safety path. Distinct cell owners mean that
    // taking one minimum per member eliminates all duplicate witness hubs.
    template<bool Track>Answer complete(V q,V k){
#ifdef LAB_COVER_ROUTING
        if(router)return density::rescue<Track>(*router,*this,q,k);
#endif
        if constexpr(Track)++log.far;
        auto& r=address[q];V home=r.cell[0];auto& far=*maps.far;
        auto& g=*maps.maps[0];auto src=g.arm.empty()?nullptr:g.arm.data()+r.arm[0];
#ifdef LAB_DECODED
        if(local_source[0])src=local_source[0];
#endif
        auto& z=tier[0].cell;auto& a=z[home];
        Answer ans;ans.reserve(min(posts,k));
        auto put=[&](U cost,V id){if(cost<INF)ans.emplace_back(D(cost),id);};
        for(V i=1;i<=a.n;++i)put(inside(0,q,src,a.item(i)),a.item(i).id);
        for(auto e:far.out[home]){
            auto v=U(r.shift)+e.base+far.plans[home].apply(e.idx,src);
            meet[e.other]=min<U>(meet[e.other],v);
        }
        for(V b=1;b<z.size();++b)if(b!=home)for(V i=1;i<=z[b].n;++i){
            auto& w=z[b].item(i);U best=INF;
            for(auto e:far.out[b]){
                if(e.base>=best)break;
                U d=U(e.base)+meet[e.other];
                if(d<best)best=min(best,d+far.plans[b].apply(e.idx,w.vec));
            }
            put(best+w.shift,w.id);
        }
        for(auto e:far.out[home])meet[e.other]=INF;
        if(ans.size()>k){nth_element(ans.begin(),ans.begin()+k,ans.end());ans.resize(k);}
        sort(ans.begin(),ans.end());return ans;
    }
    struct Pending{Item z;const Transfer::Term* a;V n,pos;};
#ifdef LAB_CONTOUR
    template<V N,bool Track,V delay,class Selector=void,bool Normal=false,bool Deferred=false,V Gauge=0>
#elif defined(LAB_NORMAL_BATCH)
    template<V N,bool Track,V delay,class Selector=void,bool Normal=false,bool Deferred=false>
#else
    template<V N,bool Track,V delay,class Selector=void>
#endif
#ifdef LAB_ORIGIN_DIRECTORY
    bool query_level(V t,V q,V k,Answer& out,Selector* selector=nullptr,const Transfer::Row* special=nullptr){
        auto& p=address[q];V b=p.cell[t];
        auto& g=*maps.maps[t];auto& h=g.cells[b];
        const auto& row=special?*special:maps.rows[t]->rows[b];
#else
    bool query_level(V t,V q,V k,Answer& out,Selector* selector=nullptr){
        auto& p=address[q];V b=p.cell[t];
        auto& g=*maps.maps[t];auto& h=g.cells[b];auto& row=maps.rows[t]->rows[b];
#endif
        auto src=g.arm.empty()?nullptr:g.arm.data()+p.arm[t];auto cell=tier[t].cell.data();
#ifdef LAB_DECODED
        if(local_source[t])src=local_source[t];
#endif
        U root=0,gate=INF;
        if(!h.port.empty()){
#ifdef LAB_CONTOUR
            if constexpr(Gauge){
                static_assert(Gauge<=3&&is_void_v<Selector>);
                gate=min<U>(INF,U(p.shift)+p.chart+1);
                if constexpr(Gauge==2)root=U(p.shift)+p.chart;
                else{
                    D mu=*min_element(src,src+h.port.size());
                    if constexpr(Gauge==1)root=U(p.shift)+mu;
                    else root=U(p.shift)+((mu+p.chart)>>1);
                }
            }else
#endif
            {
#ifdef LAB_PORT_HEIGHT
            if(height_kind==2)root=p.shift;else
#endif
            root=U(p.shift)+*min_element(src,src+h.port.size());
            gate=min<U>(INF,root+row.stop);
#ifdef LAB_BELLMAN
            if(certified)gate=p.certificate;
#endif
            if constexpr(!is_void_v<Selector>){
                if constexpr(requires{selector->max_transfer;})gate=min(gate,root+selector->max_transfer);
            }
            }
        }
        D upper=D(gate);
        alignas(32) U best[N];
        V count=0;bool ready=false;
#ifdef LAB_NORMAL_BATCH
        using C=KeyOrder<Normal>;
        bool sealed=false;
#endif
        auto sort_batch=[&](){
            if(ready)return;
#ifdef LAB_NORMAL_BATCH
            fill(best+count,best+N,C::invalid);C::template sort<N>(best);
            if(count>=k){count=k;upper=C::length(best[k-1]);sealed=true;}
#else
            fill(best+count,best+N,U(INT64_MAX));
#ifdef LAB_HAS_VSORT
            if(network_available())sort_detail::run<N>(best);else
#endif
            sort(best,best+N);
            if(count>=k){count=k;upper=best[k-1]>>32;}
#endif
            ready=true;
        };
        auto push=[&](V id,U value){
            if(value>upper||value>=gate)return;
#ifdef LAB_NORMAL_BATCH
            U key=C::pack(value,id);
            if constexpr(Deferred)if(sealed&&k<N){
                if(key>=best[k-1])return;
                ready=false;best[count++]=key;
                if(count==N)sort_batch();
                return;
            }
#else
            U key=(value<<32)|id;
#endif
            if(ready){
                if(key>=best[k-1])return;
                V j=k-1;
                while(j&&best[j-1]>key){best[j]=best[j-1];--j;}
                best[j]=key;
#ifdef LAB_NORMAL_BATCH
                upper=C::length(best[k-1]);
#else
                upper=best[k-1]>>32;
#endif
            }else{
                best[count++]=key;
                if(count==N)sort_batch();
            }
        };
        if constexpr(Track){++log.reads;log.live+=cell[b].n;log.local+=cell[b].n;}
        for(V i=1;i<=cell[b].n;++i){
            auto& z=cell[b].item(i);
            push(z.id,inside(t,q,src,z));
        }
        Pending buffer[delay?delay:1];V have=0;
        auto eval=[&](const Item& z,const Transfer::Term* a,V n,V pos){
            U v=INF;
#ifdef LAB_RESIDENCE
            if constexpr(Track){++log.visits;log.resident+=z.vec!=g.arm.data()+address[z.id].arm[t];}
#endif
#ifdef LAB_PORT_HEIGHT
            if constexpr(Track)++log.evaluated;
#endif
#ifdef LAB_DEST_LAYOUT
            if constexpr(Track&&is_void_v<Selector>){
                // Count distinct physical 64-byte lines of this one
                // candidate. No latency or hit prediction is involved.
                V count=0,unique=0;
                for(V i=0;i<n;++i){
                    bool new_line=true,new_index=true;
                    auto id=uintptr_t(z.vec+a[i].b)>>6;
                    for(V j=0;j<i;++j){
                        if(id==(uintptr_t(z.vec+a[j].b)>>6))new_line=false;
                        if(a[i].b==a[j].b)new_index=false;
                    }
                    count+=new_line;unique+=new_index;
                }
                log.observed+=count;log.theoretical+=(unique+15)/16;
            }
#endif
            if constexpr(!is_void_v<Selector>){
                v=selector->template cost<Track>(pos,src,z,a,n);
            }else for(V j=0;j<n;j++){
                auto e=a[j];v=min(v,U(src[e.a])+e.d+z.vec[e.b]);
            }
            push(z.id,v+p.shift+z.shift);
        };
        auto flush=[&](){
            for(V i=0;i<have;++i){
                auto& z=buffer[i];eval(z.z,z.a,z.n,z.pos);
            }
            have=0;
        };
        if(!h.port.empty()){
            V begin=0;
            auto finish=row.targets.size();
            for(size_t i=0;i<finish;++i){
#ifdef LAB_LIVE_RANKS
                if constexpr(requires{selector->next(V(i));}){
                    i=selector->next(V(i));
                    if(i>=finish)break;
                    begin=i?row.targets[i-1].end:0;
                }
#endif
                auto e=row.targets[i];
                U bound=root+e.floor;
#ifdef LAB_CONTOUR
                // Entries store INF + a signed residual. Its sum with the
                // query height is a lower bound and may still be negative.
                if constexpr(Gauge)bound=max<U>(INF,bound)-INF;
#endif
                if(bound>upper)break;
                if constexpr(delay)if(i+6<finish)__builtin_prefetch(cell+row.targets[i+6].cell,0,2);
                auto& a=cell[e.cell];
                if constexpr(Track){++log.reads;log.live+=a.n;}
                if(a.n&&begin<e.end){
                    const Transfer::Term* v=row.pairs.data()+begin;
                    V n=e.end-begin;
#ifdef LAB_PROFILE_CODES
                    if constexpr(requires{selector->substitute(V(i),v,n);})
                        selector->substitute(V(i),v,n);
#endif
                    auto consume=[&](const Item& z){
                        if(bound+z.shift>upper)return;
                        if constexpr(Track&&is_void_v<Selector>)log.terms+=n;
                        if constexpr(delay){
                            if constexpr(requires{selector->prefetch(V(i),z,v);})selector->prefetch(V(i),z,v);
                            else __builtin_prefetch(z.vec+v->b,0,2);
                            buffer[have++]={z,v,n,V(i)};
                            if(have==delay)flush();
                        }else eval(z,v,n,V(i));
                    };
#ifdef LAB_PLANE
                    if constexpr(requires{selector->prefix_size(e.cell,a,src,v,n,upper,p.shift,push);}){
                        auto count=selector->prefix_size(e.cell,a,src,v,n,upper,p.shift,push);
                        for(V j=count+1;j<=a.n;++j)consume(a.item(j));
                    }else
#endif
                    {
                        consume(a.first);
                        for(V j=1;j<a.n;++j)consume(a.more[j-1]);
                    }
                }
                begin=e.end;
            }
            if constexpr(delay)if(have)flush();
        }
        // Any non-capped survivor is strictly below the uncovered threshold.
        // An uncovered equal-distance ID cannot be dismissed by count alone.
        if(count<k&&gate<INF){
#ifdef LAB_FRONTIER
            // Only the final failed near level may expose its complete
            // strict prefix. No sorting or truncation has happened yet.
            if(t==0&&save_partial){
                out.reserve(count);
                for(V i=0;i<count;++i){
#ifdef LAB_NORMAL_BATCH
                    out.emplace_back(C::length(best[i]),C::id(best[i]));
#else
                    out.emplace_back(V(best[i]>>32),V(best[i]));
#endif
                }
            }
#endif
            return false;
        }
        sort_batch();
        out.reserve(count);
#ifdef LAB_NORMAL_BATCH
        for(V i=0;i<count;i++)out.emplace_back(C::length(best[i]),C::id(best[i]));
#else
        for(V i=0;i<count;i++)out.emplace_back(V(best[i]>>32),V(best[i]));
#endif
        return true;
    }
    template<V N,bool Track,V delay>Answer run(V q,V k){
        Answer ans;
        for(V j=choose(k)+1;j--;){
            if(query_level<N,Track,delay>(enabled[j],q,k,ans))return ans;
            if constexpr(Track)++log.wide;
        }
        return complete<Track>(q,k);
    }
    template<bool Track=false>Answer ask(V q,V k){
        if(!q||q>=address.size()||!k)throw invalid_argument("bad packed query");
        if(!posts)return {};
        if(use_prefix(k)){
            if constexpr(Track)++log.tried;
            Answer ans;
            if(prefix->attempt(q,k,ans)){if constexpr(Track)++log.hit;return ans;}
        }
        if(k<=32)return mode==0?run<32,Track,0>(q,k):run<32,Track,16>(q,k);
        if(k<=64)return mode==0?run<64,Track,0>(q,k):run<64,Track,16>(q,k);
        return complete<Track>(q,k);
    }
    size_t bytes()const{
        size_t n=sizeof(*this)+sizeof(FastMap)-sizeof(CommonAncestors)+f.ancestors.bytes()
            +maps.extra()+maps.far->bytes()+meet.capacity()*4+address.capacity()*sizeof(Address)
            +(c.id.capacity()+c.offset.capacity()+c.par.capacity()+c.root.capacity())*4;
        for(auto& t:maps.rows)n+=t->map.bytes()+t->bytes();
        for(auto& t:tier)n+=t.cell.capacity()*sizeof(Header)+t.pool.capacity()*sizeof(Item);
        if(prefix)n+=prefix->bytes();
        return n;
    }
};
} // namespace lab
