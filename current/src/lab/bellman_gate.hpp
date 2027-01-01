#pragma once
// Exact distance to the first target with a wrong score in a static near
// table. Uses only its retained walk expressions, cells and original edges.
#include "lift.hpp"
namespace lab::first_bad {
using U=uint64_t;
struct Counts{
    U core=0,cells=0,rows=0,pairs=0,terms=0,rim=0,anchors=0,arcs=0;
    U evaluations=0,comparisons=0,violations=0,external=0,saved=0,checks=0;
    U improved=0,better=0,equal=0,infinite=0,old_inf=0,probe=0,max_probes=0;
    U fixed_wrong=0,sites=0;
    double compile=0,resolve=0;
};
struct Result{
    Counts stats;
    vector<D> lower,exact;
    size_t bytes()const{return sizeof(Result)+sizeof(D)*(lower.capacity()+exact.capacity());}
};
struct Builder{
    using Term=Transfer::Term;
    struct Arc{V u,v;D w;};
    struct Region{
        vector<V> member,origins,contacts;
        vector<Arc> leaving;
    };
    struct Notice{D price;V target;};
    struct Profile{
        V x;
        D first=INF,out=INF;
        vector<Notice> check;
    };
    struct Block{V start=0,end=0;bool active=false;};
    const Factor& f;
    const PortalMap& m;
    vector<Region> areas;
    vector<Block> selected;
    vector<D> labels,estimate,incoming,delta;
    vector<size_t> pos;
    vector<V> group;
    vector<Arc> arcs;
    vector<Profile> plans;
    Result result;
    Counts& stats;
    Builder(const Graph& g,const Factor& table)
        :f(table),m(table.map),areas(m.cells.size()),selected(m.cells.size()),
         estimate(m.node.size(),INF),incoming(m.node.size(),INF),pos(m.node.size()),stats(result.stats){
        check(f.symbolic_bytes&&!f.guarded&&!f.runs&&m.node.size()==g.size()&&m.parent.size()==g.size(),
              "requires an unmodified lazy layer with its own local distances");
        auto t=now();stats.core=m.node.size()-1;stats.cells=m.cells.size()-1;
        result.lower.resize(g.size(),INF);result.exact.resize(g.size(),INF);
        vector<D> tmp;
        for(V x=1;x<g.size();++x){
            auto& r=m.node[x];V b=r.cell;
            auto& a=areas[b];bool rim=false;
            for(auto e:g[x])if(m.node[e.v].cell!=b){
                a.leaving.push_back({x,e.v,e.w});rim=true;++stats.arcs;
            }
            if(rim){a.contacts.push_back(x);++stats.rim;}
            if(!r.depth&&!rim)++stats.anchors;
            if(!rim&&r.depth){a.member.push_back(x);continue;}
            a.origins.push_back(x);++stats.sites;
            V h=m.cells[b].port.size();
            check(h>0,"contact missing port");
            auto z=f.expand(b,m.arm.data()+r.arm,tmp);
            V w=h+f.book[b].ends.size();
            pos[x]=labels.size();labels.insert(labels.end(),z,z+w);
        }
        stats.compile=now()-t;
    }
    const D* data(V x)const{return labels.data()+pos[x];}
    D old(V x)const{
        auto& r=m.node[x];V b=r.cell;auto& c=m.cells[b];if(c.port.empty())return INF;
        auto p=m.arm.data()+r.arm;
        return D(min<U>(INF,U(f.rows[b].stop)+*min_element(p,p+c.port.size())));
    }
    static D score(const D* x,const D* y,const Transfer::Row& row,Block block){
        U d=INF;
        for(V i=block.start;i<block.end;++i){
            auto u=row.pairs[i];d=min(d,U(x[u.a])+u.d+y[u.b]);
        }
        return D(d);
    }
    // At f we only need endpoint values inside selected cells. All other
    // destinations have infinite estimates and can be merged into endpoint 0.
    void prepare(V b){
        auto& row=f.rows[b];
        group.clear();arcs.clear();plans.clear();
        group.push_back(b);selected[b].active=true;
        V from=0;
        for(auto e:row.targets){
            if(selected[e.cell].active||e.end<=from)throw logic_error("malformed table");
            selected[e.cell]={from,e.end,true};from=e.end;
            group.push_back(e.cell);++stats.pairs;
        }
        stats.terms+=from;
        for(V d:group)for(auto e:areas[d].leaving){
            V dest=m.node[e.v].cell;
            if(dest==b)continue; // home is exact
            if(!selected[dest].active)e.v=0;
            arcs.push_back(e);
        }
        for(V x:areas[b].origins){
            auto& p=plans.emplace_back(Profile{x});
            for(V d:group){
                if(d==b){
                    for(V y:areas[b].contacts)estimate[y]=m.same(x,y);
                }else{
                    for(V y:areas[d].contacts)estimate[y]=score(data(x),data(y),row,selected[d]);
                    stats.evaluations+=areas[d].contacts.size();
                }
            }
            incoming[0]=INF;
            for(auto a:arcs)incoming[a.v]=min(incoming[a.v],estimate[a.u]+a.w);
            stats.comparisons+=arcs.size();
            p.first=p.out=incoming[0];stats.external+=p.out<INF;
            for(V d:group)if(d!=b)for(V y:areas[d].contacts){
                D val=incoming[y];incoming[y]=INF;
                if(val<estimate[y]){
                    ++stats.violations;
                    if(val<p.out){p.check.push_back({val,y});p.first=min(p.first,val);++stats.saved;}
                }
            }
            sort(p.check.begin(),p.check.end(),[](auto u,auto v){return tie(u.price,u.target)<tie(v.price,v.target);});
            store(x,p.first,p.first);
        }
    }
    void store(V x,D lower,D exact){
        D before=old(x);
        if(before>lower||lower>exact)throw logic_error("weaker proof than near cutoff");
        stats.improved+=before<lower;stats.better+=lower<exact;stats.equal+=exact==lower;
        stats.infinite+=exact==INF;stats.old_inf+=before==INF;
        ++stats.rows;
        result.lower[x]=lower;result.exact[x]=exact;
    }
    void solve(V b){
        auto& a=areas[b];auto& row=f.rows[b];
        vector<D> tmp;
        delta.resize(plans.size());
        for(V x:a.member){
            D floor=INF,upper=INF;V j=0;
            for(auto& p:plans){
                D d=delta[j++]=m.same(x,p.x);
                floor=min(floor,d+p.first);upper=min(upper,d+p.out);
            }
            if(floor!=upper){
                ++stats.probe;
                auto src=f.expand(b,m.arm.data()+m.node[x].arm,tmp);U before=stats.checks;
                j=0;
                for(auto& p:plans){
                    D off=delta[j++];
                    if(upper==floor)break;
                    if(off+p.first>=upper)continue;
                    for(auto z:p.check){
                        D step=off+z.price;if(step>=upper)break;
                        ++stats.checks;
                        if(step<score(src,data(z.target),row,selected[m.node[z.target].cell])){
                            upper=step;break;
                        }
                        ++stats.fixed_wrong;
                    }
                }
                stats.max_probes=max(stats.max_probes,stats.checks-before);
            }
            store(x,floor,upper);
        }
        for(V d:group)selected[d].active=false;
    }
    Result run(){
        for(V b=1;b<areas.size();++b){
            double t=now();
            prepare(b);stats.compile+=now()-t;t=now();
            solve(b);stats.resolve+=now()-t;
        }
        check(stats.rows==stats.core&&stats.sites==stats.rim+stats.anchors,"missing row");
        return move(result);
    }
};
} // namespace lab::first_bad
