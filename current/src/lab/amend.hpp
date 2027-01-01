#pragma once
// Source and destination are actual vertices of the two endpoint cells.
// A shared correction is valid for an entire directed pair of regions.
#include "entries.hpp"
namespace lab::amend {
using U=uint64_t;
using J=int64_t;
constexpr J DONE=numeric_limits<J>::max();
struct Term {V a,b;D d;bool operator==(const Term&)const=default;};
struct Plan {
    vector<Term> terms;
    J next=DONE;
};
struct Counts{
    U popped=0,home=0,initial=0,matched=0,chosen=0,bridges=0;
    U projects=0,visits=0,pruned=0,externals=0,pending=0,streamed=0,followup=0,checks=0,tighter=0,above=0;
    double route_s=0,cert_s=0;
};
struct Layer{
    vector<Plan> rows;
    vector<D> safe,exact;
    explicit Layer(const PortalMap& m):rows(m.cells.size()),safe(m.node.size(),INF),exact(safe){}
};
struct Solver:entries::Solver{
    struct Event{
        J key;D price,offset;V source;
        const Hit* begin;const Hit* end;
        bool operator>(const Event& b)const{
            return tie(key,price,source,begin->second)>tie(b.key,b.price,b.source,b.begin->second);
        }
    };
    struct Alert{V f;D low,out;vector<Hit> list;};
    vector<D> mu,gap,inbox;
    vector<vector<V>> own;
    vector<Event> q;
    Counts stats;
    explicit Solver(const Core& c,const Factor& f,bool prune=true)
        :entries::Solver(c,f,prune),mu(m.node.size()),gap(mu.size()),inbox(mu.size(),INF),own(mu.size()){
        for(V x=1;x<m.node.size();++x){
            auto& a=m.node[x];
            V v=m.cells[a.cell].port.size();
            if(v)mu[x]=*min_element(m.arm.data()+a.arm,m.arm.data()+a.arm+v);
        }
    }
    inline D same_end(V u,V v)const{
        return slot[u]==UINT32_MAX?m.same(u,v):bridge[slot[u]].local[pos[v]];
    }
    // heads and previous link all current terms with the same destination.
    void accept(vector<Term>& used,Term z){
        V d=m.node[z.b].cell;
        previous.push_back(heads[d]);heads[d]=V(used.size());
        used.push_back(z);
    }
    void release(const vector<Term>& used){
        for(auto e:used)heads[m.node[e.b].cell]=UINT32_MAX;
        previous.clear();
    }
    template<bool Interior>bool hides(const vector<Term>& used,V a,V w,D price)const{
        for(V j=heads[m.node[w].cell];j!=UINT32_MAX;j=previous[j]){
            auto e=used[j];
            U d=U(e.d)+(Interior?gap[e.a]:same_end(a,e.a));
            if(d<=price&&same_end(e.b,w)<=price-d)return true;
        }
        return false;
    }
    // h must be 1-Lipschitz within each source region. Pass mu, zero,
    // or the exact H-th distance (only contact values are needed here).
    Plan select(V b,V budget,const vector<D>& h){
        double before=now();Plan ans;
        q.clear();previous.clear();
        auto add=[&](V f,D offset,const vector<Hit>& s){
            if(s.empty()||offset+s.front().first>=INF)return;
            D p=offset+s.front().first;
            q.push_back({J(p)-h[f],p,offset,f,s.data(),s.data()+s.size()});
        };
        for(auto& a:profiles[b])if(slot[a.site]!=UINT32_MAX)add(a.site,0,a.faults);
        make_heap(q.begin(),q.end(),greater<Event>());
        while(!q.empty()){
            pop_heap(q.begin(),q.end(),greater<Event>());
            auto e=q.back();
            V a=e.source,w=e.begin->second;D t=e.price;J key=e.key;++stats.popped;
            if(++e.begin==e.end||(e.price=e.offset+e.begin->first)>=INF)q.pop_back();
            else{
                e.key=J(e.price)-h[a];q.back()=e;
                push_heap(q.begin(),q.end(),greater<Event>());
            }
            if(m.node[w].cell==b){++stats.home;continue;}
            if(near(a,w)<=t){++stats.initial;continue;}
            if(hides<false>(ans.terms,a,w,t)){++stats.matched;continue;}
            if(ans.terms.size()==budget){ans.next=key;break;}
            accept(ans.terms,{a,w,t});++stats.chosen;
            auto n=q.size();add(a,t,bridge[slot[w]].arcs);
            if(q.size()!=n){push_heap(q.begin(),q.end(),greater<Event>());++stats.bridges;}
        }
        release(ans.terms);
        stats.route_s+=now()-before;
        return ans;
    }
    // Only the source actually responsible for a new walk needs its
    // outgoing stream. Projection accounts for it at every other source.
    void certify(V b,Layer& state){
        double before=now();
        auto& row=state.rows[b];
        auto& t=row.terms;
        vector<Term> used;
        previous.clear();
        for(auto v:t){accept(used,v);own[v.a].push_back(V(used.size()-1));}
        vector<Alert> p;
        for(auto& f:profiles[b]){
            V a=f.site;
            auto& alert=p.emplace_back(Alert{a,INF,INF,{}});
            touched.clear();
            auto claim=[&](V w,D price){
                ++stats.projects;
                if(m.node[w].cell==b||price>=inbox[w])return;
                if(inbox[w]==INF)touched.push_back(w);
                inbox[w]=price;
            };
            for(auto [price,w]:f.faults)claim(w,price);
            for(auto j:own[a]){
                auto z=used[j];
                for(auto [d,w]:bridge[slot[z.b]].arcs)claim(w,z.d+d);
            }
            for(V w:touched){
                ++stats.visits;
                D u=inbox[w];inbox[w]=INF;
                if(near(a,w)<=u||hides<false>(used,a,w,u)){++stats.pruned;continue;}
                alert.low=min(alert.low,u);
                V dest=m.node[w].cell;
                auto& z=search[b];
                auto it=lower_bound(z.begin(),z.end(),dest,[](auto e,V dc){return e.other<dc;});
                if(heads[dest]==UINT32_MAX&&(it==z.end()||it->other!=dest)){
                    ++stats.externals;alert.out=min(alert.out,u);
                }else{alert.list.emplace_back(u,w);++stats.pending;}
            }
            sort(alert.list.begin(),alert.list.end());
            own[a].clear();
        }
        auto solve=[&](V x){
            ++stats.streamed;
            D l=INF,u=INF;
            for(auto& z:p){
                D d=m.same(x,z.f);gap[z.f]=d;
                l=min(l,D(d+z.low));u=min(u,D(d+z.out));
            }
            state.safe[x]=l;
            if(l<u){
                ++stats.followup;
                auto& t=f.rows[b];
                auto* values=f.expand(b,m.arm.data()+m.node[x].arm,tmp);
                for(auto& z:p){
                    D d=gap[z.f];
                    if(d+z.low>=u)continue;
                    for(auto [v,w]:z.list){
                        D price=d+v;
                        if(price>=u)break;
                        ++stats.checks;
                        V dest=m.node[w].cell;
                        auto& r=search[b];
                        auto it=lower_bound(r.begin(),r.end(),dest,[](auto e,V dc){return e.other<dc;});
                        if(it!=r.end()&&it->other==dest&&pivots::B::score(values,scratch.data(w),t,it->block)<=price)continue;
                        if(!hides<true>(used,x,w,price)){u=price;break;}
                    }
                    if(l==u)break;
                }
            }
            state.exact[x]=u;
            stats.tighter+=l<u;stats.above+=u==INF;
        };
        for(auto& z:p)solve(z.f);
        for(V x:scratch.areas[b].member)solve(x);
        release(used);stats.cert_s+=now()-before;
    }
    Layer prefix(const Layer& full,V budget,const vector<D>& h){
        Layer state(m);
        for(V b=1;b<m.cells.size();++b){
            auto& a=full.rows[b];auto& d=state.rows[b];
            if(a.terms.size()<=budget)d=a;
            else{
                d.terms.assign(a.terms.begin(),a.terms.begin()+budget);
                auto e=a.terms[budget];d.next=J(e.d)-h[e.a];
            }
            certify(b,state);
        }
        return state;
    }
    Layer run(V budget,const vector<D>& h){
        check(h.size()==m.node.size(),"unaligned heights");
        Layer state(m);
        for(V b=1;b<m.cells.size();++b){
            state.rows[b]=select(b,budget,h);certify(b,state);
        }
        return state;
    }
};
} // namespace lab::amend
