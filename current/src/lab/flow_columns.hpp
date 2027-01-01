#pragma once
#include "waypoint.hpp"
#include "witness_flow.hpp"
// Compile only witnessed contact prices. The graph geometry and the owner
// labels are checked against the independent original-network assignment.
// Missing prices represent a forbidden walk, not a large finite discount.
namespace lab::flow_columns{
using U=uint64_t;
using List=vector<V>;
using Row=witness_flow::Row;
using Selection=waypoint::Selection;
struct Contact{
    V core=0;
    D cutoff=INF;
    List price;
};
struct Cell{
    List hubs,forward,incident;
    vector<Contact> boundary;
    List low,high;
    V slot(V h)const{
        auto p=lower_bound(hubs.begin(),hubs.end(),h);
        if(p==hubs.end()||*p!=h)throw logic_error("price column missing");
        return V(p-hubs.begin());
    }
    void measure(const PortalMap& m){
        low.assign(hubs.size(),INF);high.assign(hubs.size(),0);
        if(hubs.empty())return;
        List at;
        for(auto& r:boundary){
            at=r.price;
            for(auto& j:boundary){
                if(r.core==j.core)continue;
                V d=m.same(r.core,j.core);
                for(V k=0;k<hubs.size();++k)at[k]=min(at[k],D(d+j.price[k]));
            }
            for(V k=0;k<hubs.size();++k){
                low[k]=min(low[k],at[k]);high[k]=max(high[k],at[k]);
            }
        }
        if(find(low.begin(),low.end(),INF)!=low.end())throw logic_error("column unused at this endpoint");
    }
    // Caller owns reusable buffers to keep expansion allocation-free.
    // offset is the minimum distance to any crossing contact of the cell.
    pair<V,V> row(const PortalMap& m,V x,List& at,List& dst)const{
        at.resize(boundary.size());D offset=INF,gate=INF;
        for(V i=0;i<boundary.size();++i){
            auto& c=boundary[i];
            D d=at[i]=m.same(x,c.core);
            offset=min(offset,d);gate=min<U>(gate,U(d)+c.cutoff+1);
        }
        if(offset==INF)offset=0;
        dst.assign(hubs.size(),INF);
        for(V i=0;i<boundary.size();++i)if(at[i]!=INF){
            V d=at[i]-offset;
            auto r=boundary[i].price.data();
            for(V j=0;j<hubs.size();++j)dst[j]=min(dst[j],D(d+r[j]));
        }
        return {offset,gate};
    }
};
struct Arc{
    V a,b;
    List hubs;
    D lower,upper;
    V order=0;
};
struct Columns{
    V H;
    vector<Cell> cells;
    vector<Arc> groups;
    struct Stats{
        U contacts=0,terms=0,names=0,prices=0,used=0,partial=0,fetched=0;
        U clipped=0,narrow=0,narrow_terms=0,single=0,short4=0,short8=0,between=0;
        V maxwidth=0,maxhubs=0,maxlower=0;
    } stat;
    Columns(const Core& c,const PortalMap& m,V goal,const vector<Row>& rows,
            const vector<Selection>& choice,V range):H(goal),cells(rows.size()){
        check(range<2&&rows.size()==m.cells.size()&&!rows.empty(),"wrong flow dimensions");
        pair<V,V> last{};
        groups.reserve(choice.size());
        for(auto& r:choice){
            V x=r.b,y=r.d;
            if(!x||!y||x==y||max(x,y)>=cells.size()||last>=pair{x,y}||r.hubs.empty())throw logic_error("record order");
            last={x,y};V i=groups.size();
            cells[x].forward.push_back(i);
            for(V b:{x,y}){
                auto& w=cells[b];w.incident.push_back(i);
                w.hubs.insert(w.hubs.end(),r.hubs.begin(),r.hubs.end());
            }
            if(!is_sorted(r.hubs.begin(),r.hubs.end())||adjacent_find(r.hubs.begin(),r.hubs.end())!=r.hubs.end())
                throw logic_error("bad flow selection");
            groups.push_back({x,y,r.hubs,INF,0});
        }
        List count(cells.size());
        for(V x=1;x<c.g.size();++x){
            V b=m.node.at(x).cell;
            auto& t=rows.at(b);
            for(auto e:c.g[x])if(m.node[e.v].cell!=b){
                auto k=count[b]++;
                if(k>=t.ports.size()||t.ports[k]!=c.orig[x])throw logic_error("original crossing disagreement");
                break;
            }
        }
        List axis;
        for(V b=1;b<cells.size();++b){
            auto& src=rows[b];
            if(count[b]!=src.ports.size())throw logic_error("missing flow ports");
            auto& w=cells[b];auto& ids=w.hubs;
            sort(ids.begin(),ids.end());ids.erase(unique(ids.begin(),ids.end()),ids.end());
            axis.clear();
            for(V h:ids){
                if(h>=c.id.size()||c.orig.at(c.id[h])!=h)throw logic_error("off-core pivot");
                axis.push_back(src.position(h));
            }
            stat.names+=ids.size();stat.maxhubs=max(stat.maxhubs,V(ids.size()));
            for(V j=0;j<src.ports.size();++j){
                V u=src.ports[j];
                auto& f=w.boundary.emplace_back(Contact{c.id.at(u),src.radius[j][range]});
                ++stat.contacts;f.price.reserve(ids.size());
                for(V k:axis){
                    D d=src.get(j,k);
                    f.price.push_back(d);stat.used+=d<INF;++stat.prices;
                }
            }
            w.measure(m);
        }
        for(auto& r:groups){
            auto& a=cells[r.a];auto& b=cells[r.b];
            for(V h:r.hubs){
                V i=a.slot(h),j=b.slot(h);
                r.lower=min(r.lower,D(a.low[i]+b.low[j]));
                r.upper=max(r.upper,D(a.high[i]+b.high[j]));
            }
            if(r.lower>=INF||r.lower>r.upper)throw logic_error("invalid flow interval");
            V width=r.hubs.size();stat.terms+=width;
            stat.maxwidth=max(stat.maxwidth,width);stat.maxlower=max(stat.maxlower,r.lower);
            stat.clipped+=r.lower>((1u<<20)-1);
            bool narrow=r.upper-r.lower<65536;
            stat.narrow+=narrow;if(narrow)stat.narrow_terms+=width;
            stat.partial+=r.upper>=INF;stat.single+=width==1;
            stat.short4+=width<=4;stat.short8+=width<=8;
            stat.between+=width<=4&&narrow;
        }
        for(auto& w:cells){
            sort(w.forward.begin(),w.forward.end(),[&](V i,V j){
                return tie(groups[i].lower,groups[i].b)<tie(groups[j].lower,groups[j].b);
            });
            for(V j=0;j<w.forward.size();++j)groups[w.forward[j]].order=j;
        }
        for(V b=1;b<cells.size();++b){
            auto& w=cells[b];
            stable_sort(w.incident.begin(),w.incident.end(),[&](V i,V j){
                return 2*groups[i].order+(groups[i].a!=b)<2*groups[j].order+(groups[j].a!=b);
            });
        }
    }
};
} // lab::flow_columns
