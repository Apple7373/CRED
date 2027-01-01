#pragma once
#include "raw.hpp"
#include <sys/wait.h>
#include <sched.h>
namespace run14 {
extern "C" Z life_meter(unsigned) __attribute__((weak));
inline bool measured(){return life_meter!=nullptr;}
inline Z heap(){return measured()?life_meter(0):0;}
inline Z cbytes=0;
inline void * counted_alloc(size_t n){auto p=std::malloc(n);if(n&&!p)throw std::bad_alloc();cbytes+=n;return p;}
inline void durable(const string& path){
 int fd=open(path.c_str(),O_RDONLY|O_CLOEXEC);if(fd<0)throw runtime_error("missing "+path);
 int rc=fsync(fd);close(fd);ensure(rc==0,"fsync "+path);
}
template<class T>inline void save_done(const string& path,const vector<T>& data){savefile(path,data);durable(path);}
inline void checked(const string& file,string data){
 stats_path(file);ofstream out(file+".tmp");out<<data;out.close();ensure(out.good(),"I/O "+file);durable(file+".tmp");filesystem::rename(file+".tmp",file);durable(filesystem::path(file).parent_path().string());
}
inline string env(const char* key,const string& def=""){const char* v=getenv(key);return v?v:def;}
struct Dataset{
 string g;int s,d,k;string task,path,dir,operation;int portion=0;
 Ids ids,qs,probe;Ops eds;
 Dataset(string g,string algo,string spec):g(g){
   replace(spec.begin(),spec.end(),':',' ');istringstream parse(spec);
   ensure(bool(parse>>s>>d>>k>>task)&&s>=0&&s<6&&d>=1&&k>0,"bad case");
   path=folder(g,s,d);dir=env("R14_OUT","raw")+"/"+algo+"/"+g+"/"+to_string(s)+"/"+to_string(d)+"/"+to_string(k)+"/";
   operation=task.substr(0,task.find('.'));
   auto p=task.find('.');if(p!=string::npos){string m=task.substr(p+1);portion=m=="b"?1:m=="p"?2:m=="a"?3:0;ensure(portion>0,"task suffix");}
 }
 void load(){
  ids=readfile<U>(path+"obj.bin");qs=readfile<U>(folder(g,s)+"q.bin");
  if(operation!="q"&&operation!="init"){
   string op=operation=="space"?"mix":operation=="warmbig"?"warm":operation;
   eds=readfile<I>(path+op+".bin");
   if(portion==3)probe=readfile<U>(path+op+".q");
   if(operation=="warmbig"||(operation=="warm"&&k>40))eds.resize(100);
  }
 }
 string base()const{return dir+task;}
 bool done()const{
   const auto f=base()+".csv";
   if(!filesystem::is_regular_file(f))return false;
   if((operation=="warm"||operation=="warmbig")&&env("R14_REWARM")=="1")return false;
   ensure(filesystem::file_size(f)>240,"incomplete result "+f);
   if(portion==2||operation=="q")ensure(filesystem::is_regular_file(base()+".ns")&&filesystem::file_size(base()+".ns")>0,"incomplete samples "+f);
   if(portion==3||operation=="q")ensure(filesystem::is_regular_file(base()+".out")&&filesystem::file_size(base()+".out")>0,"incomplete answers "+f);
   return true;
 }
};
struct Static {
 U N=0; Z read_ns=0,prep_ns=0,static_b=0,static_kib=0,static_peak=0,disk_b=0,extra_b=0;
 string details="";
};
inline Z calibrate(){
 Z a=0;for(int i=0;i<20000;++i){auto t=tick();a+=tick()-t;}return (a+10000)/20000;
}
inline void dump(const string& label,const Dataset& p,const Static& b,Z init,Z initb,Z endb,Z rss0,Z rss1,Z elapsed,Z series,Z obs,Z edits,Z ins,Z digest,Z warmup,Z clock_delta,Z minor,Z major,Z active,Z h,Z qpeak,Z uidx){
 const char* v=getenv("R14_REV");string rev=v?v:"main";
 ostringstream out;out<<"method,graph,si,seed,den,k,task,n,objects,read_ns,prep_ns,init_ns,static_bytes,init_bytes,after_bytes,static_kib,ready_kib,after_kib,peak_kib,disk_bytes,wall_ns,series_ns,count,edits,inserts,digest,warmup,clock_ns,minflt,majflt,active,check,core,revision,object_file_bytes\n"
 <<label<<','<<p.g<<','<<p.s<<','<<seedOf(p.s)<<','<<p.d<<','<<p.k<<','<<p.task<<','<<b.N<<','<<p.ids.size()<<','<<b.read_ns<<','<<b.prep_ns<<','<<init<<','<<b.static_b<<','<<initb<<','<<endb<<','<<b.static_kib<<','<<rss0<<','<<rss1<<','<<max(b.static_peak,qpeak)<<','<<b.disk_b<<','<<elapsed<<','<<series<<','<<obs<<','<<edits<<','<<ins<<','<<digest<<','<<warmup<<','<<clock_delta<<','<<minor<<','<<major<<','<<active<<','<<h<<','<<sched_getcpu()<<','<<rev<<','<<uidx<<'\n';
 checked(p.base()+".csv",out.str());
}
template<class Service>void one(Service& api,Dataset& p,string label){
 p.load();auto &b=api.info;auto k=p.k;
 if(p.d<=10000&&b.N/p.d!=p.ids.size()&&p.g!="CHN")throw runtime_error("n/den mismatch");
 Ids block,series,checkq;vector<Z> samples;const size_t count=p.qs.size()-1000;
 bool query=p.operation=="q",audit=p.portion==3,per=p.portion==2,space=p.operation=="space";
 bool warm=p.operation=="warm"||p.operation=="warmbig",init_only=p.operation=="init";
 if(query){ensure(count==10000,"query count");block.resize(count*k);series.resize(count*k);}
 if(audit){ensure(p.eds.size()==p.probe.size(),"probe count");checkq.resize(p.eds.size()*2*k);}
 if(per||query)samples.resize(query?count:p.eds.size());
 Z clk=calibrate(),rss0=0,firstb=0,endb=0,total=0,recorded=0,digest=0,ins=0,checks=0,warmed=0,rows=0,startmem=heap()+cbytes;
 rusage before{},after{};
 Z t0=tick();api.init(p);Z ready=tick();Z init_ns=ready-t0;
 if(!env("R14_STAGES").empty())cerr<<"CANDIDATES "<<p.base()<<" "<<t0<<" "<<ready<<endl;
 if(measured())firstb=heap()+cbytes-startmem;
 rss0=rss();
 cerr<<"READY "<<p.base()<<" init_ms="<<init_ns/1e6<<" rss="<<rss0<<" b="<<firstb<<endl;
 auto xfer=[&](U x,U* output){return api.query(x,output,k);};
 Z expected=p.ids.size();for(I u:p.eds)if(u>0){ins++;expected++;}else --expected;
 if(query){
  Ids tmp(k);for(int z=0;z<1000;z++){ensure(xfer(p.qs[z],tmp.data())==U(k),"warm answer");digest=mix(digest,tmp[0]);}
  warmed=1000;
  getrusage(RUSAGE_SELF,&before);Z a=tick();U wrong=0;
  for(size_t j=0;j<count;j++)wrong+=xfer(p.qs[j+1000],block.data()+j*k)!=U(k);
  total=tick()-a;getrusage(RUSAGE_SELF,&after);ensure(!wrong,"main answer length");
  for(int z=0;z<1000;z++){ensure(xfer(p.qs[z],tmp.data())==U(k),"warm answer");digest=mix(digest,tmp[0]);}
  for(size_t j=0;j<count;j++){
   auto t=tick();U nids=xfer(p.qs[j+1000],series.data()+j*k);samples[j]=tick()-t;
   if(nids!=U(k))throw runtime_error("series answer length");
  }
  rows=count;recorded=accumulate(samples.begin(),samples.end(),Z(0));
  for(U v:block)digest=mix(digest,v);
  ensure(block==series,"query replay differs");
  save_done(stats_path(p.base()+".out"),block);
 }else if(!init_only){
  rows=p.eds.size();
  if(warm&&env("R14_WARM_N")!=""){rows=stoul(env("R14_WARM_N"));p.eds.resize(rows);ins=count_if(p.eds.begin(),p.eds.end(),[](int i){return i>0;});expected=p.ids.size()+2*ins-rows;}
  if(audit){
    Z qty=p.ids.size();
    for(size_t j=0;j<rows;j++){
      int u=p.eds[j];api.change(u);qty+=u>0?1:Z(-1);
      if(api.live(abs(u))!=(u>0))throw runtime_error("member at update");
      U *a=checkq.data()+(2*j)*k;
      U want=(p.operation=="big")?U(min<Z>(qty,k)):U(k);
      if(api.query(p.probe[j],a,want)!=want||api.query(abs(u),a+k,want)!=want)throw runtime_error("audit length at "+to_string(j));
    }
    save_done(stats_path(p.base()+".out"),checkq);
  }else{
    getrusage(RUSAGE_SELF,&before);auto a=tick();
    if(per){
     for(size_t j=0;j<rows;j++){auto t=tick();api.change(p.eds[j]);samples[j]=tick()-t;}
    }else{
     for(auto u:p.eds)api.change(u);
    }
    total=tick()-a;getrusage(RUSAGE_SELF,&after);if(per)recorded=accumulate(samples.begin(),samples.end(),Z(0));
    if(warm)warmed=rows;
  }
 }
 if(measured())endb=heap()+cbytes-startmem;
 auto rss1=rss(),pk=peak();
 if(!samples.empty())save_done(stats_path(p.base()+".ns"),samples);
 vector<uint8_t> live(b.N+1);
 for(U v:p.ids)live[v]=1;
 for(I u:p.eds){auto v=abs(u);if(live[v]==(u>0))throw runtime_error("invalid op");live[v]=(u>0);}
 Z active=0;for(U v=1;v<=b.N;++v){bool exists=api.live(v);if(exists!=bool(live[v]))throw runtime_error("membership "+to_string(v));if(exists){++active;checks=mix(checks,v);}}
 ensure(active==expected,"count mismatch");
 if(!query&&!space&&!init_only&&!warm&&!audit){
   U small=U(k);Ids last(small*32);
   if(k<=40){for(int j=0;j<32;j++){U got=xfer(p.qs[1000+j],last.data()+j*small);if(got!=small)throw runtime_error("after length");}for(U v:last)digest=mix(digest,v);}
 }
 dump(label,p,b,init_ns,firstb,endb,rss0,rss1,total,recorded,rows,p.eds.size(),ins,digest,warmed,clk,after.ru_minflt-before.ru_minflt,after.ru_majflt-before.ru_majflt,active,checks,pk,api.blob());
 cerr<<"DONE "<<p.base()<<" n="<<rows<<" wall_ms="<<total/1e6<<" peak_kib="<<pk<<endl;
 api.finish();
}
template<class F>int isolate(F work){
 fflush(nullptr);cout.flush();cerr.flush();
 auto pid=fork();if(pid<0)throw runtime_error("fork");
 if(!pid){try{work();fflush(nullptr);_exit(0);}catch(exception&e){cerr<<"ERROR "<<e.what()<<endl;_exit(42);}}
 int st;while(waitpid(pid,&st,0)<0)if(errno!=EINTR)throw runtime_error("waitpid");
 if(WIFSIGNALED(st))return 128+WTERMSIG(st);return WEXITSTATUS(st);
}
template<class Service>int execute(int argc,char**argv){
 if(argc<3)throw runtime_error("GRAPH si:den:k:job ...");
 Service api;string label=api.label();if(measured())label+="_mem";
 string graph=argv[1];vector<Dataset> tasks;
 if(!env("R14_ADMITTED").empty())ensure(env("R14_ADMITTED")==graph,"unexpected graph");
 if(!env("R14_GATE_REQUIRED").empty())ensure(env("R14_ADMITTED")==graph,"admission required");
 for(int j=2;j<argc;++j){Dataset p(graph,label,argv[j]);if(!p.done())tasks.push_back(p);}
 if(tasks.empty())return 0;
 auto static_begin=tick();
 api.start(graph);
 if(!env("R14_STAGES").empty())cerr<<"STAGE "<<static_begin<<" "<<tick()<<endl;
 auto &z=api.info;z.static_kib=rss();z.static_peak=peak();
 cerr<<"STATIC "<<graph<<' '<<label<<" rss="<<z.static_kib<<" read="<<z.read_ns/1e9<<" prep="<<z.prep_ns/1e9<<" mem="<<z.static_b<<" "<<z.details<<endl;
 if(!env("R14_STATIC").empty()){
  ostringstream o;o<<graph<<' '<<label<<' '<<z.N<<' '<<z.read_ns<<' '<<z.prep_ns<<' '<<z.static_b<<' '<<z.static_kib<<' '<<z.static_peak<<' '<<z.disk_b<<' '<<z.details<<'\n';checked(env("R14_STATIC"),o.str());
 }
 int fail=0;
 for(auto& p:tasks){
   if(p.done())continue;
   if(filesystem::exists("run/pause."+label))return 79;
   cerr<<"BEGIN "<<p.base()<<" epoch="<<time(nullptr)<<endl;
   int r=isolate([&]{one(api,p,label);});
   if(r){cerr<<"FAILED "<<p.base()<<" rc="<<r<<endl;fail=r;if(r>=128||env("R14_KEEP")!="1")return r;}
 }
 return fail;
}
}
