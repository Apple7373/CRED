#include "directed_topk.hpp"
using namespace std;
using namespace lab::dr;
using lab::check;using lab::now;using lab::peak_kb;using lab::V;
using Hash=uint64_t;
static void feed(Hash& a,uint64_t x){a=(a^x)*1099511628211ull;}
struct Stream{
    V n,m,k,q,seed;
    string name,den,path;
    vector<V> init,points,edit;
    vector<char> ops;
    vector<Best> answers;
    Hash input=1469598103934665603ull,digest=0;
    size_t returned=0,shortage=0,empty=0;
    Stream(string tag,string d,V n,V q,V k,V seed):n(n),k(k),q(q),seed(seed),name(tag),den(d){
        m=V(stod(den)*n);check(m&&m<n&&k&&q,"invalid stream size");
        path="build/regions/"+tag+"-"+d+"-"+to_string(q)+"-"+to_string(k)+"-"+to_string(seed)+".truth";
        mt19937_64 rng(seed);
        vector<V> ids(n);iota(ids.begin(),ids.end(),1u);shuffle(ids.begin(),ids.end(),rng);
        init.assign(ids.begin(),ids.begin()+m);
        feed(input,n);feed(input,m);feed(input,k);feed(input,q);feed(input,seed);
        for(V x:init)feed(input,x);
        for(V i=0;i<2*q;++i){points.push_back(1+rng()%n);feed(input,points.back());}
        size_t count=m;
        for(V i=0;i<q;++i){
            if(i%2==0){
                V p=rng()%count;edit.push_back(ids[p]);ops.push_back('d');
                swap(ids[p],ids[--count]);
            }else{
                V p=count+rng()%(n-count);edit.push_back(ids[p]);ops.push_back('i');
                swap(ids[p],ids[count++]);
            }
            feed(input,edit.back());feed(input,ops.back());
        }
        answers.resize(2*q);
    }
    void archive(bool make){
        fstream io(path,ios::binary|(make?(ios::out|ios::trunc):ios::in));check(bool(io),"truth file not open "+path);
        auto number=[&](auto& z){
            if(make)io.write((char*)&z,sizeof(z));else io.read((char*)&z,sizeof(z));
            if(!io)throw runtime_error("broken directed truth");
        };
        Hash hash=input;number(hash);check(hash==input,"incompatible stream");
        digest=hash;
        for(auto& row:answers){
            V size=row.size();number(size);check(size<=k,"answer too long");
            if(!make)row.resize(size);
            feed(digest,size);returned+=size;shortage+=size<k;empty+=!size;
            Item prev{0,0};
            for(auto& a:row){
                number(a.first);number(a.second);
                check(a.second>=1&&a.second<=n&&a.first<inf&&prev<a,"unordered truth");prev=a;
                feed(digest,a.first);feed(digest,a.second);
            }
        }
        auto tmp=digest;number(tmp);check(tmp==digest,"truth checksum");
        if(!make)check(io.peek()==EOF,"trailing truth");
    }
};
struct RowOracle:Oracle{
    using Oracle::Oracle;
    bool live(V x)const{return Oracle::live[x];}
};
struct Timing{
    size_t falls=0,visits=0;
    double qs=0,ms=0;
    Online::Counts walk;
    template<class Index>void time(Index& a,Stream& s,const Reach* rc,bool ref=false){
        auto query=[&](V v){return rc?rc->ask(a,v,s.k,falls):a.ask(v,s.k);};
        if(!ref)s.archive(false);
        vector<Best> out(ref?0:2*s.q);
        vector<Best>& dest=ref?s.answers:out;
        for(V i=0;i<min(s.q,V(256));++i){
            auto v=s.points[(s.q-1-i)];auto row=query(v);
            if(!ref)check(row==s.answers[s.q-1-i],"bad directed warmup");
        }
        falls=0;if constexpr(is_same_v<Index,RowOracle>)a.visits=0;
        auto start=now();
        for(V i=0;i<s.q;++i)dest[i]=query(s.points[i]);
        auto mid=now();
        for(V i=0;i<s.q;++i){
            a.change(s.ops[i],s.edit[i]);
            dest[s.q+i]=query(s.points[s.q+i]);
        }
        auto end=now();qs=mid-start;ms=end-mid;
        if constexpr(is_same_v<Index,RowOracle>)visits=a.visits;
        if(ref)s.archive(true);
        else for(V i=0;i<2*s.q;++i)if(s.answers[i]!=out[i]){
            cerr<<s.name<<" "<<s.seed<<" "<<i<<" "<<s.points[i]<<" got "<<out[i].size()<<" expected "<<s.answers[i].size()<<"\n";
            throw logic_error("directed benchmark mismatch");
        }
        if constexpr(is_same_v<Index,Online>)if(!rc){
            Online step(a.trees,a.m,s.init);
            for(V i=0;i<2*s.q;++i){
                if(i>=s.q)step.change(s.ops[i-s.q],s.edit[i-s.q]);
                check(step.ask<true>(s.points[i],s.k)==s.answers[i],"cost replay");
            }
            walk=step.count;
        }
    }
};
static vector<string> words(const string& src){
    istringstream is(src);vector<string> a;string t;while(is>>t)a.push_back(t);return a;
}
int main(int argc,char** argv)try{
    if(argc==2&&string(argv[1])=="header"){
        cout<<"graph,n,arcs,method,target,density,k,obj,seed,q,input,digest,returned,shortage,empty,build_s,init_s,bytes,peak_kb,static_s,mixed_s,q_us,mix_qps,visits,falls,complete,core,cells,ports,entries,exits,cross,overlay,reentry_paths,reentry_pairs,pairs,raw,essential,stars,terms,compiled,columns,both_better,singletons,local,live,targets,nonempty,examined,tree,rejected,split_s,local_s,global_s,unique_columns\n";
        return 0;
    }
    check(argc==8,"directed_run SJCD|SFU|... METHOD CAP Q K 'SEEDS' 'DENSITIES'");
    string name=argv[1],method=argv[2];V cap=stoul(argv[3]),q=stoul(argv[4]),k=stoul(argv[5]);
    check(name.size()>=2&&(name.back()=='U'||name.back()=='D'),"append D/U to name");
    auto g=load(name.substr(0,name.size()-1),name.back()=='U');
    size_t arcs=0;for(auto& row:g)arcs+=row.size();
    bool ref=method=="oracle",row=method=="row",partial=method=="partial";
    bool known=ref||row||partial||method=="group"||method=="cut"||method=="plain"||method=="full";
    check(known,"bad directed method");
    auto start=now();
    unique_ptr<Pendants> p;unique_ptr<RegionMap> m;unique_ptr<Reach> rc;
    if(!ref&&!row){
        p=make_unique<Pendants>(g,method!="plain");
        m=make_unique<RegionMap>(p->g,cap,method!="full",method=="group"||partial);
    }
    if(row||partial)rc=make_unique<Reach>(g,128);
    double build_s=now()-start;
    cout<<setprecision(11);
    for(string seed:words(argv[6]))for(string den:words(argv[7])){
        Stream s(name,den,g.size()-1,q,k,stoul(seed));Timing t;size_t bytes=0;double init=0;
        auto f=now();
        if(p){
            Online index(*p,*m,s.init);init=now()-f;
            t.time(index,s,rc.get());bytes=index.bytes()+p->bytes()+m->bytes();
        }else{
            RowOracle index(g,s.init);init=now()-f;
            t.time(index,s,rc.get(),ref);bytes=index.bytes();
        }
        if(rc)bytes+=rc->bytes();
        auto w=m?m->work:RegionMap::Work{};auto l=t.walk;
        cout<<name<<','<<s.n<<','<<arcs<<','<<method<<','<<cap<<','<<den<<','<<s.k<<','<<s.m<<','<<seed<<','<<s.q
            <<','<<s.input<<','<<s.digest<<','<<s.returned<<','<<s.shortage<<','<<s.empty
            <<','<<build_s<<','<<init<<','<<bytes<<','<<peak_kb()<<','<<t.qs<<','<<t.ms<<','<<1e6*t.qs/s.q<<','<<s.q/t.ms
            <<','<<t.visits<<','<<t.falls<<','<<(rc?rc->complete:0)<<','<<(p?p->g.size()-1:0)<<','<<(m?m->cell.size():0)
            <<','<<w.boundaries<<','<<w.entries<<','<<w.exits<<','<<w.cross<<','<<w.overlay_arcs
            <<','<<w.corrections<<','<<w.reentries<<','<<w.pairs<<','<<w.raw<<','<<w.essential
            <<','<<w.stars<<','<<w.terms<<','<<w.compiled<<','<<w.columns<<','<<w.both_better<<','<<w.only_one
            <<','<<l.local<<','<<l.live<<','<<l.targets<<','<<l.hits<<','<<l.terms<<','<<l.same<<','<<l.rejected
            <<','<<w.split_s<<','<<w.local_s<<','<<w.global_s<<','<<w.unique<<"\n"<<flush;
    }
    return 0;
}catch(const exception& e){cerr<<e.what()<<'\n';return 1;}
