#pragma once
#include "base.hpp"
namespace lab {
// Independent of index choice. All timed sources are drawn without
// replacement. Initial object IDs are drawn using a new seed.
struct Challenge{
    string graph,den,trace;
    V n,events,seed,depth;
    Work w;
    vector<V> warm,after;
    uint64_t hash=0;
    static string prepare(string code,const string& t){
        if(t!="uniform"&&t!="toggle"&&t!="cluster"&&t!="move"&&t!="drain"&&t!="hot")
            throw invalid_argument("invalid challenge type");
        setenv("TRACE",t.c_str(),1);return code;
    }
    Challenge(const Graph& g,string code,string density,string pattern,V seed,V count=10000)
     :graph(code),den(density),trace(pattern),n(g.size()-1),events(count),seed(seed),
      depth(env_int("LAB_TRIAL_DEPTH",density=="0.001"||density=="0.1"?40:20)),
      w(n,prepare(code,pattern),den,count,count,seed,&g){
        check(seed!=20261212&&count>0&&count%2==0&&uint64_t(count)*2+1000<=n&&depth>=1&&depth<=1024,"invalid fresh experiment");
        mt19937_64 rng(uint64_t(seed)*971+37);
        vector<char> used(n+1);
        auto sample=[&](){
            V x;do{x=1+rng()%n;}while(used[x]);
            used[x]=1;return x;
        };
        if(pattern=="hot"){
            // A separate skew control, with replacement. It is never
            // aggregated into the primary no-repeat comparison.
            auto save=w.qs;
            for(V i=0;i<1000;i++)warm.push_back(save[rng()%save.size()]);
            for(V i=0;i<count;i++)after.push_back(save[rng()%save.size()]);
        }else{
            for(V i=0;i<1000;i++)warm.push_back(sample());
            for(auto& v:w.qs)v=sample();
            for(V i=0;i<count;i++)after.push_back(sample());
        }
        for(auto list:{&w.objs,&warm,&w.qs,&after})for(V v:*list)hash=hash_id(hash,v);
        for(auto [op,v]:w.updates){hash=hash_id(hash,op);hash=hash_id(hash,v);}
    }
    string file()const{
        return "build/trial."+graph+"."+den+"."+trace+"."+to_string(seed)+"."+to_string(events)+"."+to_string(depth)+".gold";
    }
    vector<Answer> load()const{
        ifstream f(file(),ios::binary);
        uint64_t stamp;f.read((char*)&stamp,8);
        check(f.good()&&stamp==hash,"missing or stale challenge truth "+file());
        vector<Answer> data(2*events);
        for(auto& a:data){
            V size;f.read((char*)&size,4);check(f.good()&&size<=depth+1,"corrupt list");
            a.resize(size);for(auto& [d,x]:a){f.read((char*)&d,4);f.read((char*)&x,4);}
            check(f.good()&&is_sorted(a.begin(),a.end()),"corrupt order");
        }
        check(f.peek()==EOF,"unexpected reference data");
        return data;
    }
};
} // namespace lab
