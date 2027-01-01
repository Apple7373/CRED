#pragma once
#include "transition.hpp"
#include "build/broad_window.hpp"
// One registration schedule for coarse, medium and fine projections.
// Each level is an independently sufficient exact query engine.
namespace lab::broad {
using U=uint64_t;
using List=vector<V>;
using Table=big_window::Table;
using Prefix=big_contact_priority::Prefix;
using Policy=handoff::Policy;
using Scales=transition::Atlas::Scales;
using Legacy=transition::Level;
using Flat=flat_cursor::Index;
using Slab=big_shadow::Plain;
using Split=big_shadow::Split;
using Mirror=big_shadow::Reader<false,false>;
using Duplex=big_shadow::Reader<true,false>;
inline constexpr Scales widths{{{4096,256},{1024,192},{256,112}}};
enum Method:V{raw,slab,mirror,split,duplex,hybrid};
inline constexpr const char* names[]={"raw","slab","mirror","split","duplex","hybrid"};
struct Layout{
    unique_ptr<Table> table;
    unique_ptr<Prefix> order;
    V span=0,cap=0,maximum=0;
    double build_s=0,order_s=0;
    Layout(const Graph& g,const Core& c,const Hierarchy& tree,pair<V,V> spec,V length){
        auto [width,budget]=spec;
        if(!width||!budget)throw invalid_argument("expected positive regional budget");
        span=width;cap=budget;
        auto start=now();
        auto geometry=make_shared<big_window::Geometry>(tree,c,width);
        auto& m=*geometry->store->maps.front();
        if(m.cells.size()>U(Entry::maxcell)+1)throw overflow_error("unsupported regional count");
        {
            contact_resolve::Dictionary source(tree,c,m,width,budget);
            contact_resolve::SelectionPlan p(source,contact_resolve::trimmed);
            flow_columns::Columns cols(c,m,budget,source.prices,p.groups,0);
            if(cols.groups.size()>UINT32_MAX)throw overflow_error("too many regional pairs");
            maximum=source.stat.maxterms;
            table=make_unique<Table>(geometry,cols,3,4);
        }
        geometry->finish(g);table->attach();build_s=now()-start;
        if(length){
            order=make_unique<Prefix>(c,*table,length,big_contact_priority::Strategy::shorten);
            order_s=order->stat.seconds;
        }
    }
    size_t shared(bool ordered)const{
        auto& geom=*table->geom;auto& m=*geom.store;
        size_t z=sizeof(*this)+sizeof(FastMap)-sizeof(CommonAncestors)+geom.fast->ancestors.bytes()+
            m.extra()+m.far->bytes()+geom.plan->bytes()+table->extra();
        for(auto& r:m.rows)z+=r->map.bytes()+r->bytes();
        if(ordered&&order)z+=order->bytes();
        return z;
    }
};
struct Atlas{
    const Core& c;
    const DeltaMap* top;
    Policy policy;
    array<unique_ptr<Layout>,3> layer;
    unique_ptr<Legacy> host;
    const Legacy* coarse=nullptr;
    array<array<V,31>,2> cut{};
    // When an existing raw index is used in the experiment only its
    // coarse geometry is borrowed, with its bytes and seconds charged.
    Atlas(const Graph& g,const Core& c,const Hierarchy& tree,Policy p,const DeltaMap* rank,
          Scales specs=widths,V length=24,V mask=7,const Legacy* older=nullptr,V groupCut=65,V threads=1)
        :c(c),top(rank),policy(move(p)),coarse(older){
        if(c.id.size()!=g.size()||g.size()!=U(policy.n)+1||policy.size()!=3||
           (rank&&rank->n!=policy.n)||(mask!=7&&mask!=6))throw invalid_argument("inconsistent geometry");
        if(mask==6&&!coarse){
            host=make_unique<Legacy>(g,c,tree,specs[0],0,groupCut,threads);
            coarse=host.get();
        }
        for(V i=0;i<3;++i){
            if(mask&(1u<<i))layer[i]=make_unique<Layout>(g,c,tree,specs[i],i?length:0);
            if(i<2){
                auto [first,last]=policy.bands[i];
                for(V z=0;z<=30;++z)cut[i][z]=first+V(handoff::ceildiv(U(last-first)*z,30));
            }
        }
    }
    V select(V m,V k)const{
        V z=k<=10?0:min(k-10,30u);return V(m>=cut[0][z])+V(m>=cut[1][z]);
    }
    bool ordered(V i,V method)const{
        return i>0&&method>=split&&(method!=hybrid||i==2)&&bool(layer[i]->order);
    }
    double time(V method)const{
        double s=top?top->seconds:0;
        for(V i=0;i<3;++i){
            if(!i&&method==hybrid)s+=coarse->seconds;
            else s+=layer[i]->build_s+(ordered(i,method)?layer[i]->order_s:0);
        }
        return s;
    }
    size_t core_bytes()const{
        return (c.id.capacity()+c.offset.capacity()+c.par.capacity()+c.root.capacity())*sizeof(V);
    }
    size_t bytes()const{return sizeof(*this)-sizeof(Policy)+policy.bytes();}
    size_t shared(V method)const{
        size_t z=bytes()+core_bytes()+(top?top->bytes():0);
        for(V i=0;i<3;++i){
            if(!i&&method==hybrid){
                auto& l=*coarse;auto& m=*l.store;
                z+=sizeof(Legacy)+sizeof(FastMap)-sizeof(CommonAncestors)+l.index->ancestors.bytes()+
                    m.extra()+m.far->bytes()+l.plan->bytes()+l.tape->bytes(l.tape->valid?flat_cursor::start:flat_cursor::gate_only);
                for(auto& r:m.rows)z+=r->map.bytes()+r->bytes();
            }else z+=layer[i]->shared(ordered(i,method));
        }
        return z;
    }
};
struct Unit{
    using Common=staging::Index;
    unique_ptr<Flat> old;
    unique_ptr<Slab> local;
    unique_ptr<Mirror> link;
    unique_ptr<Split> dense;
    unique_ptr<Duplex> pair;
    Common* ptr=nullptr;
    template<V Method>void load(const Atlas& a,V i){
        auto& c=a.c;
        if constexpr(Method==hybrid){
            if(!i){
                if(!a.coarse)throw invalid_argument("missing ordinary coarse level");
                auto& t=*a.coarse;
                old=make_unique<Flat>(c,*t.index,*t.plan,*t.tape,List{},flat_cursor::start);
                old->mode=residence::Mode::native;ptr=old.get();return;
            }
        }
        auto& l=a.layer[i];if(!l)throw invalid_argument("missing projection");
        bool ordered=a.ordered(i,Method);
        bool shadow=(Method==mirror||Method==duplex||(Method==hybrid&&i==1));
        if(ordered&&shadow){pair=make_unique<Duplex>(c,*l->order,List{});ptr=pair.get();}
        else if(ordered){dense=make_unique<Split>(c,*l->order,List{});ptr=dense.get();}
        else if(shadow){link=make_unique<Mirror>(c,*l->table,List{});ptr=link.get();}
        else{local=make_unique<Slab>(c,*l->table,List{});ptr=local.get();}
    }
    template<V M>void change(char op,V id){
        if constexpr(M==hybrid)if(old)return old->change(op,id);
        if constexpr(M==hybrid||M==split)if(dense)return dense->change(op,id);
        if constexpr(M==duplex)if(pair)return pair->change(op,id);
        if constexpr(M==mirror||M==duplex||M==hybrid)if(link)return link->change(op,id);
        local->change(op,id);
    }
    template<V M,bool Track>Answer ask(V q,V k){
        if constexpr(M==hybrid)if(old)return old->template search<flat_cursor::start,Track>(q,k);
        if constexpr(M==hybrid||M==split)if(dense)return dense->template ask<Track>(q,k);
        if constexpr(M==duplex)if(pair)return pair->template ask<Track>(q,k);
        if constexpr(M==mirror||M==duplex||M==hybrid)if(link)return link->template ask<Track>(q,k);
        return local->template ask<Track>(q,k);
    }
    void verify(){if(link)link->verify();if(pair)pair->verify();}
    size_t bytes()const{
        if(old)return old->bytes()+old->plan.bytes()+sizeof(Legacy);
        size_t n=pair?pair->bytes():dense?dense->bytes():link?link->bytes():local->bytes();
        return n+sizeof(Layout);
    }
    U used()const{return pair?pair->chosen:dense?dense->chosen:0;}
    U linked()const{return pair?pair->references:link?link->references:0;}
};
template<V M,bool Count=false>struct Index{
    static_assert(M>=slab&&M<=hybrid);
    const Atlas& a;
    unique_ptr<handoff::Registry> directory;
    array<Unit,3> unit;
    array<staging::Index*,3> level{};
    unique_ptr<compact::Reader> rank;
    transition::Stats record;
    V posts=0;
    explicit Index(const Atlas& a,const List& ids):a(a){
        directory=make_unique<handoff::Registry>(a.policy,ids);posts=directory->size();
        for(V i=0;i<3;++i){unit[i].template load<M>(a,i);level[i]=unit[i].ptr;}
        if(a.top)rank=make_unique<compact::Reader>(*a.top,ids);
        directory->init([&](V i,char op,V x){unit[i].template change<M>(op,x);});
        validate();
    }
    V size()const{return posts;}
    void prepare(V k){if(!k)throw invalid_argument("positive k required");}
    void validate()const{
        if(rank)check(rank->posts==posts,"bit count mismatch");
        check(directory->size()==posts,"directory count");
        U total=0;
        for(V i=0;i<3;++i){
            check(level[i]->posts==directory->length(i),"layer count mismatch");
            total+=level[i]->posts;
        }
        check(total<=2ull*posts,"too many registrations");
    }
    void change(char op,V x){
        auto edit=[&](V i,char action,V id){
            unit[i].template change<M>(action,id);
            if constexpr(Count)++record.modified[i];
        };
        V before=posts;
        if constexpr(Count)record.safe+=directory->state.stable(op=='i'?before+1:before-1);
        V cost=directory->change(op,x,edit);
        posts=directory->size();
        if(rank)rank->change(op,x);
        if constexpr(Count){
            ++record.edits;record.writes+=cost;record.peak=max(record.peak,cost);
            record.area+=posts;check(cost<=1+a.policy.residual,"membership bound");
            V d=directory->state.count;
            record.dual+=d&&d==posts;record.partial+=d&&d<posts;
            record.full+=U(posts)+d;record.changes+=cost==1+a.policy.residual;
            validate();
        }
    }
    template<bool Track=false>Answer ask(V q,V k){
        if(!q||q>a.policy.n||!k)throw invalid_argument("invalid query");
        if constexpr(Track)++record.requests;
        if(!posts)return {};
        if(rank&&double(posts)*rank->m.length>=1.25*double(k)*rank->m.n){
            if constexpr(Track)++record.tried;
            Answer out;
            if(rank->template attempt<5>(q,k,out)){
                if constexpr(Track)++record.hits;
                return out;
            }
        }
        V i=a.select(posts,k);
        if constexpr(Track){
            check(level[i]->posts==posts,"reading incomplete level");++record.chosen[i];
        }
        return unit[i].template ask<M,Track>(q,k);
    }
    size_t bytes()const{
        size_t n=sizeof(*this)+a.bytes()+(rank?rank->bytes():0)+directory->bytes();
        for(auto& b:unit)n+=b.bytes();
        return n-2*a.core_bytes();
    }
};
} // namespace lab::broad
