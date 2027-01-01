#pragma once
#include "handoff.hpp"
#include "partial_views.hpp"
#include "compact_rank.hpp"
// Three complete geometric readers. Only the requested complete layer
// is searched; a truncated nearest-vertex prefix is never authoritative.
namespace lab::transition{
using U=uint64_t;
using Policy=handoff::Policy;
using Band=handoff::Band;
using Plan=residence::Plan;
using Program=flat_cursor::Program;
using F=flat_cursor::Index;
using P=partial_views::Index;
using Prefix=partial_views::Prefix;
enum Method:V{direct,all_slab,all_native,bounded,hybrid,raw};
inline constexpr const char* names[]={"direct","all_slab","all_native","bounded","hybrid","raw"};
inline Policy defaults(V n){
    check(n>=50000,"set explicit service bands for small graphs");
    auto at=[&](V d){return V(handoff::ceildiv(n,d));};
    return Policy(n,{{at(4096),at(2400)},{at(450),at(220)}},3);
}
struct Level{
    unique_ptr<LiftMaps> store;
    unique_ptr<FastMap> index;
    unique_ptr<Plan> plan;
    unique_ptr<Program> tape;
    unique_ptr<Prefix> prefix;
    double seconds=0;
    Level(const Graph& g,const Core& c,const Hierarchy& h,LiftMaps::Setting spec,V group,V relay_width,V workers=1){
        auto start=now();
        store=make_unique<LiftMaps>(h,c.g,vector<LiftMaps::Setting>{spec},"lazy",true,workers,true,relay_width);
        lineage::expand(*store,lineage::Method::minimax);
        index=make_unique<FastMap>(g,*store,0);
        plan=make_unique<Plan>(*store);
        tape=make_unique<Program>(*store);
        if(tape->valid&&group)prefix=make_unique<Prefix>(c.g,*store,*tape,group);
        seconds=now()-start;
    }
};
struct Atlas{
    using Scales=array<LiftMaps::Setting,3>;
    const Core& c;
    const DeltaMap* top;
    Policy policy;
    array<unique_ptr<Level>,3> level;
    array<array<V,31>,2> cut{};
    Atlas(const Graph& g,const Core& c,const Hierarchy& h,Policy p,const DeltaMap* rank,
          Scales widths={{{4096,256},{1024,192},{256,112}}},V group=64,V relay_width=65,V workers=1)
        :c(c),top(rank),policy(move(p)){
        check(c.id.size()==g.size()&&g.size()==U(policy.n)+1&&policy.size()==3&&(!rank||rank->n==policy.n),"inconsistent scale inputs");
        for(V i=0;i<3;++i){
            level[i]=make_unique<Level>(g,c,h,widths[i],i?group:0,relay_width,workers);
            if(i<2){
                auto [first,last]=policy.bands[i];
                for(V z=0;z<=30;++z)cut[i][z]=first+V(handoff::ceildiv(U(last-first)*z,30));
            }
        }
    }
    V select(V m,V k)const{
        V z=k<=10?0:min(k-10,30u);
        return V(m>=cut[0][z])+V(m>=cut[1][z]);
    }
    double time()const{
        double t=0;for(auto& b:level)t+=b->seconds;
        return t+(top?top->seconds:0);
    }
};
struct Stats{
    U requests=0,tried=0,hits=0,edits=0,writes=0,safe=0,dual=0,partial=0,area=0,full=0,changes=0;
    V peak=0;
    array<U,3> chosen{},modified{};
};
template<V M,bool Count=false>struct Index{
    static_assert(M>=all_slab&&M<=raw);
    static constexpr bool capped=M>=bounded;
    const Atlas& a;
    unique_ptr<handoff::Registry> directory;
    array<unique_ptr<F>,3> base;
    array<unique_ptr<P>,3> grouped;
    array<F*,3> level;
    unique_ptr<compact::Reader> rank;
    Stats record;
    V posts=0;
    explicit Index(const Atlas& a,const vector<V>& ids):a(a){
        for(V i=0;i<3;++i){
            auto& d=*a.level[i];auto& c=a.c;
            if(d.prefix){
                grouped[i]=make_unique<P>(c,*d.index,*d.plan,*d.tape,d.prefix.get(),vector<V>{},partial_views::switch_long);
                level[i]=grouped[i].get();
            }else{
                base[i]=make_unique<F>(c,*d.index,*d.plan,*d.tape,vector<V>{},flat_cursor::start);
                level[i]=base[i].get();
            }
            // No live row exists until init(), so no stale slab ownership.
            if(M==all_native||M==raw||(M==hybrid&&i==2))level[i]->mode=residence::Mode::native;
        }
        if(a.top)rank=make_unique<compact::Reader>(*a.top,ids);
        posts=ids.size();
        if constexpr(capped){
            directory=make_unique<handoff::Registry>(a.policy,ids);
            directory->init([&](V i,char op,V x){level[i]->change(op,x);});
        }else for(F* t:level)for(V x:ids)t->change('i',x);
        validate();
    }
    void prepare(V k){if(!k)throw invalid_argument("positive k required");}
    void validate()const{
        if(rank)check(rank->posts==posts,"bit count");
        if(directory)check(directory->size()==posts,"live count");
        U total=0;
        for(V i=0;i<3;++i){
            check(level[i]->posts==(directory?directory->length(i):posts),"layer length");
            total+=level[i]->posts;
        }
        check(total<=U(capped?2:3)*posts,"too many live regional memberships");
    }
    void change(char op,V x){
        auto edit=[&](V i,char action,V id){
            level[i]->change(action,id);
            if constexpr(Count)++record.modified[i];
        };
        V price=3;
        if constexpr(capped){
            if constexpr(Count)record.safe+=directory->state.stable(op=='i'?posts+1:posts-1);
            price=directory->change(op,x,edit);
        }else for(V i=0;i<3;++i)edit(i,op,x);
        if(rank)rank->change(op,x);
        if(op=='i')++posts;else --posts;
        if constexpr(Count){
            ++record.edits;record.writes+=price;record.peak=max(record.peak,price);
            record.area+=posts;
            if constexpr(capped){
                check(price<=1+a.policy.residual,"excessive work");
                V count=directory->state.count;
                record.dual+=count&&count==posts;record.partial+=count&&count<posts;
                record.full+=U(posts)+count;
                record.changes+=price==1+a.policy.residual;
            }else record.full+=3*U(posts);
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
            check(level[i]->posts==posts,"reading a partial registration");++record.chosen[i];
        }
        if(auto p=grouped[i].get())return p->template query<partial_views::switch_long,Track>(q,k);
        return level[i]->template search<flat_cursor::start,Track>(q,k);
    }
    size_t bytes()const{
        auto& c=a.c;
        size_t core=(c.id.capacity()+c.offset.capacity()+c.par.capacity()+c.root.capacity())*4;
        size_t n=sizeof(*this)+sizeof(a)-sizeof(Policy)+a.policy.bytes()+
            (rank?rank->bytes():0)+(directory?directory->bytes():0);
        for(V i=0;i<3;++i){
            auto& b=*a.level[i];
            n+=sizeof(Level)+(grouped[i]?grouped[i]->bytes():base[i]->bytes());
            if(i)n-=core;
            if(level[i]->mode==residence::Mode::native)n+=b.plan->bytes();
        }
        return n;
    }
};
} // namespace lab::transition
