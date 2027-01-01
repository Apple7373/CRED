#pragma once
#include "window_table.hpp"
#include "catalog_cover.hpp"
#include "relay_driver.hpp"
// Compile from the same port transfer search as the fixed-budget index.
// Projection onto actual cross-edge contacts produces a new, asymmetric
// domain of certified pairs. No H-ranks or original-graph SSSPs required.
namespace lab::contact_resolve{
using U=uint64_t;
using List=vector<V>;
using Selection=waypoint::Selection;
using Row=witness_flow::Row;
enum Policy:V{all_peaks,trimmed,common};
struct Dictionary{
    struct Stats {
        U contacts=0,cells=0,expanded=0,settled=0,cartesian=0,raw=0,accepted=0,discarded=0;
        U targets=0,zero=0,columns=0,slots=0,finite=0,terms=0,shrunken=0,arms=0;
        V maxraw=0,maxterms=0,maxcol=0;
        double search_s=0,price_s=0;
    } stat;
    vector<Row> prices;
    vector<Selection> arcs;
    vector<D> stop;
    static List number(const Hierarchy& t,const Core& c,V width,const PortalMap& m){
        List mass(t.ord.size()+1,1),names={0};
        for(V x:t.ord){
            if(V p=t.parent[x])mass[p]+=mass[x];
            if(mass[x]>=width){
                if(m.node[x].depth!=0||c.id[c.orig[x]]!=x)throw logic_error("incorrect upper-rank numbering");
                names.push_back(c.orig[x]);
            }
        }
        check(names.size()==m.overlay.size(),"incompatible ownership numbering");
        return names;
    }
    Dictionary(const Hierarchy& t,const Core& c,const PortalMap& m,V width,V budget,
               relay::Policy rule=relay::Policy::ball):prices(m.cells.size()),stop(m.cells.size(),INF){
        check(budget>0&&width>0&&c.orig.size()==m.node.size(),"unavailable core geometry");
        auto start=now();auto& s=stat;s.cells=m.cells.size()-1;
        vector<Factor::Collect> book(m.cells.size());
        {
            auto orig=number(t,c,width,m);
            relay::Context ctx(m,rule);relay::Executor run(m,ctx);
            for(V b=1;b<m.cells.size();++b){
                Transfer::Row r;
                V cap=min(budget,V(m.cells.size()));
                for(;;){
                    run.construct<true>(b,r,cap);
                    if(r.stop>0)break;
                    // A zero stop certifies no distance. Include all ties
                    // at the shared ports before closing an integer ball.
                    if(cap==m.cells.size())throw logic_error("zero full-row cutoff");
                    cap=min<U>(m.cells.size(),2ull*cap);r=Transfer::Row{};++s.expanded;
                }
                auto& cell=m.cells[b];V n=cell.port.size();
                stop[b]=r.stop;s.settled+=r.settled;s.cartesian+=r.cartesian;
                s.raw+=r.pairs.size();s.targets+=r.targets.size();
                auto first=arcs.size();
                for(V j=0;j<r.targets.size();++j){
                    auto& v=r.targets[j];V d=v.cell;auto& dest=m.cells[d];
                    auto& terms=run.found[j];auto& labels=run.peak[j];
                    check(terms.size()==labels.size()&&!terms.empty(),"misaligned relay terms");
                    s.maxraw=max(s.maxraw,V(terms.size()));
                    List hubs;hubs.reserve(terms.size());
                    for(V k=0;k<terms.size();++k){
                        auto p=terms[k];auto w=labels[k];
                        if(p.d>=r.stop){++s.discarded;continue;}
                        if(!w.peak||w.peak>=orig.size()||w.left>p.d)throw logic_error("incorrect portal witness");
                        V h=orig[w.peak];s.zero+=p.d==0;++s.accepted;
                        book[b].add(h,n,p.a,w.left);
                        book[d].add(h,dest.port.size(),p.b,p.d-w.left);
                        hubs.push_back(h);
                    }
                    if(hubs.empty()){++s.shrunken;continue;}
                    sort(hubs.begin(),hubs.end());hubs.erase(unique(hubs.begin(),hubs.end()),hubs.end());
                    s.terms+=hubs.size();s.maxterms=max(s.maxterms,V(hubs.size()));
                    arcs.push_back({b,d,move(hubs)});
                }
                sort(arcs.begin()+first,arcs.end(),[](auto& a,auto& b){return a.d<b.d;});
            }
        }
        auto mid=now();s.search_s=mid-start;
        for(V x=1;x<m.node.size();++x){
            V b=m.node[x].cell;
            for(auto edge:c.g[x])if(m.node[edge.v].cell!=b){
                prices[b].ports.push_back(c.orig[x]);++s.contacts;break;
            }
        }
        for(V b=1;b<m.cells.size();++b){
            auto& row=prices[b];auto& dict=book[b];V n=m.cells[b].port.size();
            for(auto [h,p]:dict.ids)row.hubs.push_back(h);
            row.prepare();
            if(!n&&!row.ports.empty())throw logic_error("outgoing edge without a separator");
            if(row.ports.empty()&&!row.hubs.empty())throw logic_error("no actual crossing");
            s.maxcol=max(s.maxcol,V(row.hubs.size()));s.columns+=row.hubs.size();s.slots+=row.price.size();
            for(V i=0;i<row.ports.size();++i){
                V x=c.id[row.ports[i]];
                auto src=m.arm.data()+m.node[x].arm;
                V mu=*min_element(src,src+n);
                // Store the largest covered integer distance, not the
                // first excluded one. Both are saturated independently.
                U cutoff=min<U>(INF,U(mu)+stop[b]);
                check(cutoff>0,"empty gate survived");
                row.radius[i][0]=row.radius[i][1]=D(cutoff-1);
                for(V k=0;k<row.hubs.size();++k){
                    V id=dict.ids.at(row.hubs[k]);auto w=dict.costs.data()+size_t(id)*n;
                    D best=INF;
                    for(V j=0;j<n;++j)best=min(best,D(src[j]+w[j]));
                    s.arms+=n;s.finite+=best<INF;
                    row.price[size_t(i)*row.hubs.size()+k]=best;
                }
            }
            dict=Factor::Collect{};
        }
        s.price_s=now()-mid;
        check(s.raw==s.discarded+s.accepted&&s.terms<=s.accepted&&s.targets==s.shrunken+arcs.size(),"term totals");
    }
};
struct SelectionPlan{
    struct Stats{
        U inspected=0,needed=0,offered=0,kept=0,forced=0,changed=0,dropped=0;
        U singleton=0,solved=0,ties=0,extended=0,hits=0,direct=0,remains=0,packed=0,nodes=0;
        U others=0,obligations=0,short4=0;V largest=0,maxmenu=0;
        double seconds=0;
    } stat;
    vector<Selection> groups;
    // No grouping on the query path, and no assumption on active objects.
    // For the ordinary case a mask represents all equal-price choices.
    static List local(const Row& a,const Row& b,const List& ids,Stats& s){
        V n=ids.size();s.offered+=n;s.maxmenu=max(s.maxmenu,n);
        List ii,jj;
        for(V h:ids){ii.push_back(a.position(h));jj.push_back(b.position(h));}
        List left(n),winner;vector<U> masks;U forced=0;
        vector<catalog::Option> options;
        if(n>64)options.resize(n);
        V demand=0;
        s.inspected+=U(a.ports.size())*b.ports.size();
        for(V i=0;i<a.ports.size();++i){
            D cutoff=a.radius[i][0];
            for(V k=0;k<n;++k)left[k]=a.get(i,ii[k]);
            for(V j=0;j<b.ports.size();++j){
                auto p=b.price.data()+size_t(j)*b.hubs.size();
                D best=INF;U mask=0;
                if(n<=64){
                    for(V k=0;k<n;++k){
                        D value=left[k]+p[jj[k]];
                        if(value<best){best=value;mask=U(1)<<k;}
                        else if(value==best)mask|=U(1)<<k;
                    }
                    if(best>cutoff||best>=INF)continue;
                    if(has_single_bit(mask)){forced|=mask;++s.singleton;}
                    else{++s.ties;masks.push_back(mask);}
                    s.hits+=popcount(mask);
                }else{
                    winner.clear();
                    for(V k=0;k<n;++k){
                        D value=left[k]+p[jj[k]];
                        if(value<best){best=value;winner.clear();}
                        if(value==best)winner.push_back(k);
                    }
                    if(best>cutoff||best>=INF)continue;
                    for(V k:winner)options[k].hits.push_back(demand);
                    s.hits+=winner.size();s.singleton+=winner.size()==1;s.ties+=winner.size()>1;
                }
                ++demand;
            }
        }
        s.needed+=demand;
        List result;
        if(n<=64){
            for(U bits=forced;bits;bits&=bits-1)result.push_back(ids[countr_zero(bits)]);
            s.forced+=result.size();
            sort(masks.begin(),masks.end());masks.erase(unique(masks.begin(),masks.end()),masks.end());
            demand=0;
            for(U v:masks)if(!(v&forced)){
                if(options.empty())options.resize(n);
                for(U x=v;x;x&=x-1)options[countr_zero(x)].hits.push_back(demand);
                ++demand;
            }
        }
        s.obligations+=demand;
        if(demand){
            catalog::Cover exact(options,demand,[](auto&){return true;},[](auto&){return 0u;});
            s.nodes+=exact.nodes;++s.solved;
            s.packed+=exact.packing.size();
            if(exact.solution.size()>exact.packing.size())++s.remains;
            for(V id:exact.solution)result.push_back(ids[id]);
            sort(result.begin(),result.end());
        }else ++s.direct;
        return result;
    }
    SelectionPlan(const Dictionary& d,Policy policy){
        auto begin=now();auto& s=stat;
        check(policy<=common,"bad pivot policy");
        groups.reserve(d.arcs.size());
        for(auto& arc:d.arcs){
            List anchors;
            if(policy==all_peaks)anchors=arc.hubs;
            else{
                auto& a=d.prices[arc.b];auto& b=d.prices[arc.d];
                if(policy==common&&arc.hubs.size()>1){
                    List choices;
                    set_intersection(a.hubs.begin(),a.hubs.end(),b.hubs.begin(),b.hubs.end(),back_inserter(choices));
                    if(!includes(choices.begin(),choices.end(),arc.hubs.begin(),arc.hubs.end()))
                        throw logic_error("local pivot missing from shared dictionary");
                    s.extended+=choices.size()-arc.hubs.size();
                    anchors=local(a,b,choices,s);
                    for(V h:anchors)s.others+=!binary_search(arc.hubs.begin(),arc.hubs.end(),h);
                }else anchors=local(a,b,arc.hubs,s);
                if(anchors.size()>arc.hubs.size())throw logic_error("local cover got longer");
            }
            if(anchors.empty()){++s.dropped;continue;}
            s.changed+=anchors.size()<arc.hubs.size();s.kept+=anchors.size();
            s.short4+=anchors.size()<=4;s.largest=max(s.largest,V(anchors.size()));
            groups.push_back({arc.b,arc.d,move(anchors)});
        }
        s.seconds=now()-begin;
        if(policy!=all_peaks)check(s.forced+s.packed<=s.kept&&s.singleton+s.ties==s.needed
            &&s.direct+s.solved==d.arcs.size(),"invalid contact reduction");
    }
};
} // namespace lab::contact_resolve
