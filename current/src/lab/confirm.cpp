// Fixed k confirmation. The candidate is frozen at width 512 and horizon 384.
// The query order, trial clock and verification are the same as strong_projected.
#include "ticket.hpp"
#include "bulk_trial.hpp"
#include "low.hpp"
using namespace lab;
using Online=ticket::Reader<16,false,12>;
struct Registered:Online{
    using Online::Online;
    Trial::Counters statistics()const{
        check(log.wide==log.far&&signal.small+signal.extra==log.visits,"inconsistent replay");
        return {log.visits,signal.small,log.local,log.far,log.reads,log.live,log.terms};
    }
};
int main(int argc,char** argv)try{
    if(argc==2&&string(argv[1])=="header"){BulkTrial::header();return 0;}
    check(argc>=6,"expected graph, method, group, slot, cases");
    string graph=argv[1],mode=argv[2];V round=stoul(argv[3]),slot=stoul(argv[4]);
    V events=env_int("EVENTS",10000);
    auto g=load_graph(dataset(graph));V n=g.size()-1;
    double start=now();
    check(mode=="deep"&&n<(1u<<30),"mode and ID range");
    Core c(g,true);V prefix;
    auto seq=load_low(graph,0,c.g,prefix);
    vector<V>().swap(c.step);vector<V>().swap(c.peeled);
    auto h=make_unique<Hierarchy>(c.g,move(seq));
    auto geom=make_shared<big_window::Geometry>(*h,c,512);
    auto& m=*geom->store->maps[0];
    unique_ptr<big_window::Table> tbl;
    double before=now();
    {
        contact_resolve::Dictionary base(*h,c,m,512,384);
        contact_resolve::SelectionPlan plan(base,contact_resolve::trimmed);
        flow_columns::Columns flow(c,m,384,base.prices,plan.groups,0);
        tbl=make_unique<big_window::Table>(geom,flow,3,4);
        auto& s=tbl->stat;
        cerr<<"tickets "<<graph<<" raw="<<base.stat.terms<<" selected="<<plan.stat.kept
            <<" stored="<<s.stored<<" distinct="<<s.unique<<" maxpos="<<s.maxpos
            <<" clipped="<<s.clipped<<" bound="<<s.bound<<" peak="<<peak_kb()<<endl;
    }
    h.reset();geom->finish(g);tbl->attach();Graph().swap(c.g);vector<V>().swap(c.orig);
    double rank_s=now()-before;
    double prep=now()-start;
    for(int j=5;j<argc;j++){
        istringstream in(argv[j]);string den,trace,word,seed_text;
        getline(in,den,':');getline(in,trace,':');getline(in,word,':');getline(in,seed_text);
        auto natural=[](const string& s){
            check(!s.empty()&&s.find_first_not_of("0123456789")==string::npos,"expected decimal number");
            uint64_t z=stoull(s);check(z&&z<=UINT32_MAX,"range");return V(z);
        };
        V k=natural(word),seed=natural(seed_text);
        cerr<<"begin "<<graph<<' '<<mode<<' '<<seed<<' '<<den<<' '<<trace<<" k="<<k
            <<" case="<<j-4<<'/'<<argc-5<<" resident_kb="<<rss_kb()<<endl;
        Challenge task(g,graph,den,trace,seed,events);
        check(k&&k<=task.depth,"k outside reference depth");
        BulkTrial result(task,k);auto& w=task.w;
        check(ifstream(task.file()).good(),"first generate "+task.file());
        auto t0=now();
        {
            Registered idx(c,*tbl,w.objs);
            idx.prepare(k);result.init=now()-t0;
            auto query=[&](V q){
                auto a=idx.ask(q,k);
                vector<V> ids;ids.reserve(a.size());
                for(auto [d,x]:a)ids.push_back(x);
                return ids;
            };
            result.bench(query,[&](char op,V v){idx.change(op,v);});
            result.bytes=idx.bytes();
        }
        auto truth=task.load();
        result.audit(g,truth);
        Registered check_idx(c,*tbl,w.objs);
        result.replay(check_idx,truth);check_idx.verify();
        check(result.ties==0&&result.bytes==check_idx.bytes(),"deterministic replay");
        result.print(mode,round,slot,prep,rank_s);
        check(!result.bad&&!result.unsorted,"invalid result");
    }
}catch(exception& e){cerr<<"confirm: "<<e.what()<<endl;return 1;}
