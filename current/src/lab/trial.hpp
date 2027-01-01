#pragma once
#include "challenge.hpp"
#include <unistd.h>
namespace lab {
static size_t rss_kb(){
    ifstream s("/proc/self/statm");size_t pages=0,live=0;
    if(!(s>>pages>>live))return 0;
    return live*size_t(sysconf(_SC_PAGESIZE))/1024;
}
struct Trial{
    const Challenge& c;
    V k;
    Times query,adds,dels,upd,mixed,both;
    vector<vector<V>> ids;
    double elapsed=0,static_s=0,init=0,infer=0,read_s=0;
    size_t verified=0,bad=0,ties=0,sets=0,unsorted=0,bytes=0,rss=0,dist_checks=0;
    uint64_t static_hash=0,mix_hash=0;
    struct Counters{
        size_t tries=0,hits=0,wide=0,repair=0,reads=0,live=0,terms=0;
        void print()const{cout<<','<<tries<<','<<hits<<','<<wide<<','<<repair<<','<<reads<<','<<live<<','<<terms;}
    } start_counts,end_counts;
    Trial(const Challenge& c,V k):c(c),k(k),ids(2*c.events){
        check(k>0&&k<=c.depth,"bad k");
        for(auto p:{&query,&adds,&dels,&upd,&mixed,&both})p->us.reserve(c.events);
    }
    template<class Ask,class Change>void bench(Ask ask,Change change){
        static volatile uint64_t sink;
        uint64_t h=0;
        for(V q:c.warm)for(V x:ask(q))h=hash_id(h,x);
        sink=h;
        rss=rss_kb();
        auto start=now();
        for(V i=0;i<c.events;i++){
            V q=c.w.qs[i];auto t=now();ids[i]=ask(q);auto last=now();
            query.add(last-t);
        }
        static_s=now()-start;
        start=now();
        for(V i=0;i<c.events;i++){
            auto [op,x]=c.w.updates[i];V q=c.after[i];
            auto t=now();change(op,x);auto m=now();ids[i+c.events]=ask(q);auto last=now();
            upd.add(m-t);(op=='i'?adds:dels).add(m-t);
            mixed.add(last-m);both.add(last-t);
        }
        elapsed=now()-start;
        rss=max(rss,rss_kb());
    }
    void audit(const lab::Graph& g,vector<Answer>& truth){
        auto state=c.w.active;Dijkstra dj(c.n);
        for(V i=0;i<ids.size();i++){
            if(i>=c.events){auto [op,x]=c.w.updates[i-c.events];state[x]=op=='i';}
            auto& a=truth[i];if(a.size()>k)a.resize(k);
            auto& hash=i<c.events?static_hash:mix_hash;
            auto& out=ids[i];bool same=out.size()==a.size();
            for(V j=0;j<out.size();j++){
                if(j>=a.size()||out[j]!=a[j].second)same=false;
                hash=hash_id(hash,out[j]);
            }
            ++verified;if(same)continue;
            V q=i<c.events?c.w.qs[i]:c.after[i-c.events];
            // Positive weights: when the kth object settles, all vertices
            // at its distance already have exact tentative distances.
            auto exact=dj.run(g,q,state,k);
            check(a==exact,"reference prefix mismatch");
            vector<D> found,want;set<V> used,expected;bool ok=true;
            for(auto [d,x]:exact){want.push_back(d);expected.insert(x);}
            for(V x:out){
                if(!x||x>=state.size()||!state[x]||!used.insert(x).second){ok=false;continue;}
                found.push_back(dj.dist[x]);
            }
            unsorted+=!is_sorted(found.begin(),found.end());sort(found.begin(),found.end());
            if(ok&&found==want){++ties;sets+=expected!=used;}else ++bad;
        }
    }
#ifndef LAB_ORIGINAL
    template<class T> void replay(T& idx,const vector<Answer>& truth){
        idx.prepare(k);
        for(V q:c.warm)idx.ask(q,k);
        auto snapshot=[&](){
            if constexpr(requires{idx.statistics();}){
                return idx.statistics();
            }else{
                auto a=idx.stats;auto b=idx.regions.count;
                return Counters{a.tried,a.accepted,b.retries,b.rebuilds,b.reads,b.live,b.terms};
            }
        };
        auto sub=[](Counters to,Counters from){
            return Counters{to.tries-from.tries,to.hits-from.hits,to.wide-from.wide,to.repair-from.repair,
                            to.reads-from.reads,to.live-from.live,to.terms-from.terms};
        };
        for(V i=0;i<2*c.events;i++){
            if(i==c.events)start_counts=snapshot();
            if(i>=c.events){auto [op,x]=c.w.updates[i-c.events];idx.change(op,x);}
            auto a=idx.template ask<true>(i<c.events?c.w.qs[i]:c.after[i-c.events],k);
            check(a==truth[i],"distance or tie order mismatch on replay");
            ++dist_checks;
        }
        end_counts=sub(snapshot(),start_counts);
    }
#endif
    static void header(){
        cout<<"graph,n,density,trace,k,seed,events,obj,method,run,slot,prep_s,prefix_s,init_s,infer_s,read_s,live_b,rss_kb,peak_kb,verified,dist_checks,invalid,ties,tie_sets,unsorted,n_insert,n_delete,work_hash,q_hash,m_hash";
        for(string tag:{"q","u","mq","pair"})for(string tail:{"","50","95","99","999","max"})cout<<','<<tag<<tail<<"_us";
        cout<<",i_us,d_us,static_qps,mix_qps";
        for(string tag:{"static_","mix_"})for(string key:{"tries","hits","wide","repairs","reads","live","terms"})cout<<','<<tag<<key;
        cout<<endl;
    }
    void print(string mode,V r,V slot,double prep,double rank_s){
        cout<<setprecision(10)<<c.graph<<','<<c.n<<','<<c.den<<','<<c.trace<<','<<k<<','<<c.seed<<','<<c.events
            <<','<<c.w.objs.size()<<','<<mode<<','<<r<<','<<slot<<','<<prep<<','<<rank_s<<','<<init<<','<<infer<<','<<read_s
            <<','<<bytes<<','<<rss<<','<<peak_kb()<<','<<verified<<','<<dist_checks<<','<<bad<<','<<ties<<','<<sets<<','<<unsorted
            <<','<<adds.us.size()<<','<<dels.us.size()<<','<<c.hash<<','<<static_hash<<','<<mix_hash;
        for(auto p:{&query,&upd,&mixed,&both})cout<<','<<p->mean()<<','<<p->quant(.5)<<','<<p->quant(.95)
            <<','<<p->quant(.99)<<','<<p->quant(.999)<<','<<p->quant(1);
        cout<<','<<adds.mean()<<','<<dels.mean()<<','<<c.events/static_s<<','<<c.events/elapsed;
        start_counts.print();end_counts.print();cout<<endl;
        cerr<<c.graph<<' '<<mode<<" r"<<r<<' '<<c.den<<' '<<c.trace<<" k="<<k<<" q="<<query.mean()
            <<" mixed="<<c.events/elapsed<<" invalid="<<bad<<endl;
    }
};
} // namespace lab
