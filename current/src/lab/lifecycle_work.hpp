#pragma once
#include "trial.hpp"
namespace lab::lifecycle {
using U=uint64_t;
using List=vector<V>;
constexpr V repeats=64;
constexpr V events=10000;
extern "C" U life_meter(unsigned) __attribute__((weak));
inline bool measuring(){return life_meter!=nullptr;}
struct Heap{
    U bytes=0,blocks=0,created=0;
    static Heap capture(){if(!measuring())return {};return {life_meter(0),life_meter(1),life_meter(2)};}
    U deallocated(Heap after)const{
        if(after.created!=created||bytes<after.bytes||blocks<after.blocks)throw logic_error("unexpected allocation in teardown");
        return bytes-after.bytes;
    }
};
template<class F> U release(F f){
    auto a=Heap::capture();f();auto b=Heap::capture();return a.deallocated(b);
}
inline U ordered_hash(const vector<CutMeta>& meta){
    U h=meta.size();
    for(V v=1;v<meta.size();++v){
        auto x=meta[v];
        for(V y:{V(x.part),V(x.part>>32),x.depth,x.level})h=hash_id(h,y);
    }
    return h;
}
struct Logs{
    double clock=0,prepare=0,convert=0,peel=0,cut=0,labels=0,project=0;
    U order=0,core=0,flat=0,shared=0,extra=0,growth=0;
    V peak=0;
    void print()const{
        cout<<','<<clock<<','<<prepare<<','<<convert<<','<<peel<<','<<cut<<','<<labels<<','<<project
            <<','<<order<<','<<core<<','<<flat<<','<<shared<<','<<extra<<','<<growth<<','<<peak;
    }
    static void header(){cout<<",clock_s,build_s,convert_s,peel_s,cut_s,labels_s,project_s,order_hash,core,flat_b,shared_b,refresh_b,shared_growth_b,build_peak_kib";}
};
struct Record{
    V seed=0,k=0,flip=0,n=0,count=0,inserts=0;
    double init=0,infer=0,write=0,read=0,inside=0,uniform=0,toggle=0,diq=0,idq=0;
    double in128=0,out128=0,in32=0,out32=0;
    U work=0,other=0,wh=0,dh=0,ih=0,proof=0,warm=0;
    U before=0,balanced=0,turned=0,blocks=0,ct_blob=0,refs=0,altrefs=0;
    V verified=0,validties=0,alternate=0,checked=0,tests=0;U visited=0,states=0;
    U start_kb=0,end_kb=0,peak=0;
    static void header(){
        cout<<"graph,n,density,method,meter,half,slot,seed,k,flip,objects,toggle_insert,work_hash,toggle_hash,blocks_hash,diq_hash,idq_hash,proof_hash,warm_hash"
            <<",init_s,infer_s,write_s,read_s,direct_init_s,uniform_s,toggle_s,diq_s,idq_s,i128_s,d128_s,i32_s,d32_s"
            <<",init_b,uniform_b,toggle_b,blocks_b,knn_file_b,ref_hash,alt_hash,verified,valid_ties,alternate,checks,probes,settled,states"
            <<",ready_kib,after_kib,peak_kib";
        Logs::header();cout<<endl;
    }
    void print(const string& g,const string& m,V h,V slot,const Logs& z)const{
        cout<<setprecision(16)<<g<<','<<n<<",0.001,"<<m<<','<<measuring()<<','<<h<<','<<slot<<','<<seed<<','<<k<<','<<flip
            <<','<<count<<','<<inserts<<','<<work<<','<<other<<','<<wh<<','<<dh<<','<<ih<<','<<proof<<','<<warm
            <<','<<init<<','<<infer<<','<<write<<','<<read<<','<<inside<<','<<uniform<<','<<toggle<<','<<diq<<','<<idq
            <<','<<in128<<','<<out128<<','<<in32<<','<<out32<<','<<before<<','<<balanced<<','<<turned<<','<<blocks<<','<<ct_blob
            <<','<<refs<<','<<altrefs<<','<<verified<<','<<validties<<','<<alternate<<','<<checked<<','<<tests<<','<<visited<<','<<states
            <<','<<start_kb<<','<<end_kb<<','<<peak;
        z.print();cout<<endl;
    }
};
// Independent, original-graph 64-bit search. Settle every vertex at the
// threshold so that a different object at a boundary tie is admissible.
struct Oracle{
    const Graph& g;
    vector<U> dist;
    List touched;
    explicit Oracle(const Graph& g):g(g),dist(g.size(),UINT64_MAX){touched.reserve(g.size());}
    void verify(V q,const vector<char>& live,const List& got,Record& r,bool diagnostic=false){
        for(V v:touched)dist[v]=UINT64_MAX;
        touched.clear();
        using Node=pair<U,V>;
        priority_queue<Node,vector<Node>,greater<Node>> pq;
        dist[q]=0;pq.emplace(0,q);touched.push_back(q);
        vector<Node> order;U last=UINT64_MAX;
        while(!pq.empty()){
            auto [d,x]=pq.top();pq.pop();
            if(d>last)break;
            if(d!=dist[x])continue;
            ++r.visited;
            if(live[x]){
                order.emplace_back(d,x);
                if(order.size()==r.k)last=d;
            }
            for(auto e:g[x])if(d+e.w<dist[e.v]){
                if(dist[e.v]==UINT64_MAX)touched.push_back(e.v);
                dist[e.v]=d+e.w;pq.emplace(dist[e.v],e.v);
            }
        }
        check(got.size()==min<size_t>(r.k,order.size()),"lookup returned wrong size");
        bool same=true;set<V> once;
        for(V i=0;i<got.size();++i){
            V x=got[i];
            if(!x||x>=live.size()||!live[x]||!once.insert(x).second||dist[x]!=order[i].first)
                throw logic_error("membership, distance or rank differs from original graph");
            if(!diagnostic){
                r.proof=hash_id(hash_id(hash_id(r.proof,q),order[i].second),V(order[i].first));
            }
            same&=x==order[i].second;
        }
        if(!diagnostic)++r.tests;else ++r.checked;
        if(!same)++r.validties;
    }
};
struct Burst{
    V width;bool addFirst;
    List ins,del;
};
struct Instance{
    Challenge reg,tog;
    vector<Burst> batch;
    vector<V> probes;
    Instance(const Graph& g,const string& name,Record& r)
      :reg(g,name,"0.001","uniform",r.seed,events),tog(g,name,"0.001","toggle",r.seed,events){
        r.n=reg.n;r.count=reg.w.objs.size();
        check(r.count>=170&&reg.depth==40&&reg.w.objs==tog.w.objs&&reg.warm==tog.warm,"bad paired challenge");
        r.work=reg.hash;r.other=tog.hash;
        for(auto [o,v]:tog.w.updates)r.inserts+=o=='i';
        mt19937_64 mix(uint64_t(r.seed)*1693+191);
        auto live=reg.w.active;auto pool=reg.w.objs;
        List pos(r.n+1);
        for(V i=0;i<pool.size();++i)pos[pool[i]]=i;
        auto move=[&](V old,V next){
            if(old==next||!live[old]||live[next]||pool[pos[old]]!=old)throw logic_error("illegal pair");
            live[old]=0;live[next]=1;
            pool[pos[old]]=next;pos[next]=pos[old];
        };
        for(V i=0;i<events;i+=2){
            auto [o,x]=reg.w.updates[i];auto [p,y]=reg.w.updates[i+1];
            if(o!='d'||p!='i')throw logic_error("expected split replacement");
            move(x,y);
        }
        for(V slot=0;slot<2;++slot){
            V width=((r.flip&1)^slot)?32:128;
            for(V t=0;t<repeats;++t){
                auto& b=batch.emplace_back(Burst{width,bool((t^(r.flip>>1))&1),{},{}});
                r.wh=hash_id(hash_id(r.wh,width),b.addFirst);
                for(V j=0;j<width;++j){
                    V z=j+mix()%(pool.size()-j);swap(pool[j],pool[z]);
                    pos[pool[z]]=z;pos[pool[j]]=j;
                    b.del.push_back(pool[j]);r.wh=hash_id(r.wh,pool[j]);
                }
                // All insertions are absent BEFORE any deletion. Each pair
                // of batches can be executed in either temporal order.
                for(V j=0;j<width;++j){
                    V v;do{v=1+mix()%reg.n;}while(live[v]);
                    b.ins.push_back(v);r.wh=hash_id(r.wh,v);live[v]=1;
                }
                for(V j=0;j<width;++j){
                    V x=b.del[j],y=b.ins[j];
                    if(!live[x]||!live[y]||pool[j]!=x)throw logic_error("bad burst");
                    live[x]=0;pool[j]=y;pos[y]=j;
                }
            }
        }
        for(int z=0;z<64;++z)probes.push_back(1+mix()%reg.n);
    }
};

// U, T are two independent edit-only replays. Q and R each use 5,000
// commands. They finish every replacement with exactly the same population
// and query as the original trial after its insertion.
enum class Task{Uniform,Toggle,DIQ,IDQ};
inline const char* purpose(Task x){
    return x==Task::Uniform?"uniform":x==Task::Toggle?"toggle":x==Task::DIQ?"diq":"idq";
}
inline void edit_state(vector<char>& mask,char op,V id){
    bool add=op=='i';
    if((!add&&op!='d')||!id||id>=mask.size()||bool(mask[id])==add)throw logic_error("invalid edit sequence");
    mask[id]=add;
}
template<class A>void validate_all(A& a,const vector<char>& mask,Record& r){
    for(V j=1;j<mask.size();++j)
        if(bool(mask[j])!=a.member(j))throw logic_error("membership mismatch at "+to_string(j));
    r.states+=mask.size()-1;
}
template<class A>void edit_only(A& a,const Instance& z,Task t,Record& r,Oracle& oracle){
    auto& stream=t==Task::Toggle?z.tog:z.reg;
    auto live=stream.w.active;
    auto start=now();
    for(auto [op,v]:stream.w.updates)a.edit(op,v);
    double elapsed=now()-start;
    if(t==Task::Toggle)r.toggle=elapsed;else r.uniform=elapsed;
    for(auto [op,v]:stream.w.updates)edit_state(live,op,v);
    validate_all(a,live,r);
    V at=t==Task::Toggle?40:0;
    for(V j=0;j<8;++j){
        V q=j?z.probes.at(at++):stream.after.back();
        oracle.verify(q,live,a.query(q),r);
    }
}
template<class A>void bursts(A& a,const Instance& z,Record& r,Oracle& oracle){
    auto live=z.reg.w.active;
    for(auto [op,x]:z.reg.w.updates)edit_state(live,op,x);
    V at=8;
    for(V j=0;j<z.batch.size();++j){
        auto& b=z.batch[j];
        for(V u=0;u<2;++u){
            bool add=b.addFirst^u;
            auto& list=add?b.ins:b.del;
            double elapsed;
            if(add){
                auto t=now();for(V v:list)a.edit('i',v);elapsed=now()-t;
                (b.width==128?r.in128:r.in32)+=elapsed;
            }else{
                auto t=now();for(V v:list)a.edit('d',v);elapsed=now()-t;
                (b.width==128?r.out128:r.out32)+=elapsed;
            }
            for(V v:list)edit_state(live,add?'i':'d',v);
            if((j%repeats)==0||(j%repeats)==31||(j%repeats)==63){
                V q=z.probes.at(at++);
                oracle.verify(q,live,a.query(q),r);
            }
        }
    }
    check(at==20,"missing checkpoints");
    validate_all(a,live,r);
}
template<bool AddFirst,class A>void triples(A& a,const Instance& z,Record& r,Oracle& oracle){
    auto& c=z.reg;
    vector<List> saved(events/2);
    auto t=now();
    for(V j=0;j<events;j+=2){
        V del=c.w.updates[j].second,ins=c.w.updates[j+1].second;
        if constexpr(AddFirst){a.edit('i',ins);a.edit('d',del);}
        else{a.edit('d',del);a.edit('i',ins);}
        saved[j>>1]=a.query(c.after[j+1]);
    }
    (AddFirst?r.idq:r.diq)=now()-t;
    auto gold=c.load();auto live=c.w.active;
    U& out=AddFirst?r.ih:r.dh;
    for(V j=0;j<events;j+=2){
        V del=c.w.updates[j].second,ins=c.w.updates[j+1].second;
        if(AddFirst){edit_state(live,'i',ins);edit_state(live,'d',del);}
        else{edit_state(live,'d',del);edit_state(live,'i',ins);}
        auto& ref=gold[c.events+j+1];auto& got=saved[j>>1];
        bool same=got.size()==min<size_t>(r.k,ref.size());
        for(V i=0;i<got.size();++i){
            V v=got[i];out=hash_id(out,v);
            if(i>=ref.size()||ref[i].second!=v)same=false;
        }
        if(!same)oracle.verify(c.after[j+1],live,got,r,true);
        ++r.verified;
    }
    validate_all(a,live,r);
}
template<class A>void exercise(A& a,const Instance& z,Task t,Record& r,Oracle& oracle,U anchor){
    U startGrowth=a.grew();
    auto capacity=[&](){
        auto b=Heap::capture().bytes;
        if(b<anchor)throw logic_error("unbalanced dynamic accounting");
        U added=a.grew()-startGrowth;
        if(b-anchor<added)throw logic_error("cut growth larger than total");
        U net=b-anchor-added;
        U manual=a.calculate();
        if(manual&&manual!=net)throw logic_error("per-object bytes differ "+to_string(manual)+" vs "+to_string(net)+" added="+to_string(added));
        return net;
    };
    auto initial=capacity();
    if(r.before&&r.before!=initial)throw logic_error("memory differs on identical reload");
    r.before=initial;
    r.start_kb=max<U>(r.start_kb,rss_kb());
    for(V v:z.reg.warm)for(V x:a.query(v))r.warm=hash_id(r.warm,x);
    if(t==Task::DIQ)triples<false>(a,z,r,oracle);
    else if(t==Task::IDQ)triples<true>(a,z,r,oracle);
    else{
        edit_only(a,z,t,r,oracle);
        if(t==Task::Uniform){
            r.balanced=capacity();
            bursts(a,z,r,oracle);
            r.blocks=capacity();
        }else r.turned=capacity();
    }
    r.end_kb=max<U>(r.end_kb,rss_kb());
    auto owned=capacity();
    auto extension=a.grew()-startGrowth;
    U actual=release([&](){a.drop();});
    if(owned!=actual||Heap::capture().bytes!=anchor+extension)throw logic_error("dynamic byte ledger differs from teardown at "+string(purpose(t))
        +" "+to_string(owned)+" vs "+to_string(actual));
}
struct Calibrate{
    double elapsed=0;
    static double measure(){
        array<double,1025> v;
        for(auto& t:v)t=now();
        for(V j=v.size()-1;j;--j)v[j]-=v[j-1];
        sort(v.begin()+1,v.end());
        return v[512];
    }
};
} // namespace lab::lifecycle
