#pragma once
#include "trial.hpp"
namespace lab {
// No timer between requests. IDs are retained, and then audited by the
// original Trial verifier against independent answers after the interval.
// The ID container, warm-up, heap calls and update order match Trial.
struct BulkTrial:Trial{
    using Trial::Trial;
    template<class Ask,class Change>void bench(Ask ask,Change change){
        static volatile uint64_t sink;
        uint64_t h=0;
        for(V q:c.warm)for(V x:ask(q))h=hash_id(h,x);
        sink=h;
        rss=rss_kb();
        double first=now();
        for(V i=0;i<c.events;++i)ids[i]=ask(c.w.qs[i]);
        double second=now();
        for(V i=0;i<c.events;++i){
            auto [op,x]=c.w.updates[i];
            change(op,x);ids[i+c.events]=ask(c.after[i]);
        }
        double third=now();
        static_s=second-first;elapsed=third-second;
        check(static_s>0&&elapsed>0,"bad timing interval");
        rss=max(rss,rss_kb());
    }
    static void header(){
        cout<<"graph,n,density,trace,k,seed,events,obj,method,run,slot,prep_s,prefix_s,init_s,infer_s,read_s,live_b,rss_kb,peak_kb,verified,dist_checks,invalid,ties,tie_sets,unsorted,n_insert,n_delete,work_hash,q_hash,m_hash,q_us,pair_us,static_qps,mix_qps,static_s,mix_s"<<endl;
    }
    void print(string name,V r,V slot,double prep,double rank_s){
        V a=0;
        for(auto x:c.w.updates)a+=x.first=='i';
        cout<<setprecision(13)<<c.graph<<','<<c.n<<','<<c.den<<','<<c.trace<<','<<k<<','<<c.seed<<','<<c.events
            <<','<<c.w.objs.size()<<','<<name<<','<<r<<','<<slot<<','<<prep<<','<<rank_s<<','<<init<<','<<infer
            <<','<<read_s<<','<<bytes<<','<<rss<<','<<peak_kb()<<','<<verified<<','<<dist_checks<<','<<bad
            <<','<<ties<<','<<sets<<','<<unsorted<<','<<a<<','<<c.events-a<<','<<c.hash<<','<<static_hash<<','<<mix_hash
            <<','<<1e6*static_s/c.events<<','<<1e6*elapsed/c.events<<','<<c.events/static_s<<','<<c.events/elapsed
            <<','<<static_s<<','<<elapsed<<endl;
        cerr<<c.graph<<' '<<name<<" r"<<r<<' '<<c.den<<' '<<c.trace<<" k="<<k<<" q="<<1e6*static_s/c.events
            <<" mixed="<<c.events/elapsed<<" invalid="<<bad<<endl;
    }
};
} // namespace lab
