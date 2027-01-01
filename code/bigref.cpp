// Offline Exp 08A only. Distances use 64 bits. Keep all objects, edits and probes as terminals.
// Degree-bounded elimination preserves every terminal distance by replacing two-edge paths
// with their exact lengths. Original-graph Dijkstra is cross checked on each checkpoint.
#define main scalar_main
#include "oracle14.cpp"
#undef main
namespace e08 {
struct Arc{U v; Z w;};
using Adj=vector<vector<Arc>>;
struct Reduced {
 const CSR& orig;
 Ids id,name;Adj graph;
 Reduced(const CSR& c,vector<unsigned char>& terminal,U cap):orig(c),id(c.n+1),name(1){
   Adj raw(c.n+1);
   deque<U> pending;
   auto offer=[&](U v){auto& a=raw[v];if(!terminal[v]&&a.size()<=cap)pending.push_back(v);};
   for(U x=1;x<=c.n;++x){
    auto& a=raw[x];a.reserve(c.off[x+1]-c.off[x]);
    for(U j=c.off[x];j<c.off[x+1];++j)a.push_back({c.edges[j].v,c.edges[j].w});
    if(a.size()<=3)offer(x);
   }
   for(int stage=0;stage<2;stage++){
    U lim=stage?cap:min(3u,cap);if(stage)for(U x=1;x<=c.n;++x)offer(x);
    while(!pending.empty()){
     U x=pending.front();pending.pop_front();auto& row=raw[x];
     if(terminal[x]||row.size()>lim)continue;
     for(auto [v,dist]:row){
      auto& a=raw[v];size_t i=0;
      while(i<a.size()&&a[i].v!=x)++i;
      ensure(i<a.size()&&a[i].w==dist,"asymmetry");a[i]=a.back();a.pop_back();
      for(auto [u,w]:row)if(u!=v){
       auto it=find_if(a.begin(),a.end(),[&](auto e){return e.v==u;});
       if(it==a.end())a.push_back({u,dist+w});else it->w=min(it->w,dist+w);
      }
      if(!terminal[v]&&a.size()<=lim)pending.push_back(v);
     }
     terminal[x]=2;vector<Arc>().swap(row);
    }
   }
   for(U x=1;x<=c.n;++x)if(terminal[x]!=2){id[x]=name.size();name.push_back(x);}
   graph.resize(name.size());Z arcs=0;
   for(U x=1;x<name.size();x++){
    auto& a=graph[x];a=move(raw[name[x]]);arcs+=a.size();
    for(auto&e:a){e.v=id[e.v];ensure(e.v>0,"lost neighbour");}
   }
   cout<<"terminals+core="<<graph.size()-1<<" arcs="<<arcs<<" rss_kib="<<rss()<<endl;
 }
};
struct Dijkstra{
 const Reduced& a;vector<Z> d;Ids used;Radix h;vector<Hit> result;
 Dijkstra(const Reduced& a):a(a),d(a.name.size(),~Z(0)){}
 void go(U q,U k,const vector<unsigned char>& live){
  h.reset();result.clear();Z bound=~Z(0);
  U root=a.id[q];ensure(root,"unkept source");h.push(0,root);used.push_back(root);d[root]=0;
  while(h.cnt){
   auto [dist,v]=h.pop();if(dist>bound)break;if(d[v]!=dist)continue;
   if(live[v]){ensure(dist<UINT32_MAX,"distance overflow");result.emplace_back(U(dist),a.name[v]);if(result.size()==k)bound=dist;}
   if(dist==bound)continue;
   for(auto e:a.graph[v]){
    Z next=dist+e.w;
    if(next<d[e.v]){if(d[e.v]==~Z(0))used.push_back(e.v);d[e.v]=next;h.push(next,e.v);}
   }
  }
  for(U x:used)d[x]=~Z(0);used.clear();
  ensure(result.size()>=k,"disconnected");sort(result.begin(),result.end());
 }
};
void run(string g,int si,int threads,U cap,U maxk,U steps){
 CSR graph(g);auto p=folder(g,si,1000);auto prefix=results(g,si,1000);
 auto obj=readfile<U>(p+"obj.bin"),probe=readfile<U>(p+"big.q");auto op=readfile<I>(p+"big.bin");
 ensure(probe.size()==op.size()&&steps<=op.size()&&steps>=2&&steps%2==0,"action length");
 string target=prefix+"bigfull.gold";
 if(steps!=op.size()||maxk!=20000)target+=".test"+to_string(steps)+"-"+to_string(maxk);
 if(filesystem::is_regular_file(target)&&filesystem::file_size(target)>0)return;
 auto start=tick();
 vector<uint8_t> term(graph.n+1);
 for(U v:obj)term.at(v)=1;
 for(size_t j=0;j<steps;++j){term.at(abs(op[j]))=1;term.at(probe[j])=1;}
 Reduced net(graph,term,cap);
 cout<<g<<" si="<<si<<" reduce_sec="<<(tick()-start)/1e9<<" peak_kib="<<peak()<<endl;
 vector<Ids> chunks(threads);vector<future<size_t>> jobs;
 const size_t N=steps*2;
 for(int t=0;t<threads;t++)jobs.push_back(async(launch::async,[&,t]{
  size_t lo=t*N/threads,hi=(t+1)*N/threads;
  auto& out=chunks[t];out.reserve((hi-lo)*(2+2*min<size_t>(obj.size()+1,maxk)+2));
  vector<unsigned char>live(net.name.size());
  for(U x:obj){ensure(net.id[x]&&!live[net.id[x]],"initial duplicate");live[net.id[x]]=1;}
  U m=obj.size();Dijkstra z(net);size_t checks=0;
  auto act=[&](size_t i){I u=op[i];U id=net.id.at(abs(u));ensure(id&&live[id]!=(u>0),"bad change");live[id]=u>0;m+=u>0?1:-1;};
  for(size_t i=0;i<(lo+1)/2;++i)act(i);
  for(size_t j=lo;j<hi;++j){
   size_t i=j/2;if((j&1)==0)act(i);
   U q=j%2?abs(op[i]):probe[i],k=min(m,maxk);
   z.go(q,k,live);
   if(j==0||j==N-1||j==N/2||j==N/2+1){
    Oracle ref(graph);vector<Hit> test;
    ref.go(q,[&](U x,Z d){if(net.id[x]&&live[net.id[x]]){ensure(d<UINT32_MAX,"original distance");test.emplace_back(U(d),x);}return test.size()>=k;});
    sort(test.begin(),test.end());ensure(test==z.result,"mismatch with uncompressed graph");++checks;
   }
   out.push_back(q);out.push_back(z.result.size());for(auto [d,v]:z.result){out.push_back(v);out.push_back(d);}
  }
  return checks;
 }));
 size_t nc=0;for(auto&j:jobs)nc+=j.get();
 ensure(nc==4||N<=4,"original probes");
 ofstream f(stats_path(target+".tmp"),ios::binary);Z size=0;
 for(auto& block:chunks){f.write((char*)block.data(),block.size()*4);size+=block.size()*4;}
 f.close();ensure(f.good(),"write reference");filesystem::rename(target+".tmp",target);
 cout<<g<<" si="<<si<<" rows="<<N<<" maxK="<<maxk<<" exact_checkpoints="<<nc<<" bytes="<<size<<" elapsed="<<(tick()-start)/1e9<<" peak_kib="<<peak()<<endl;
}
}
#ifndef R14_NO_BIGMAIN
int main(int argc,char**argv)try{
 ensure(argc>=4,"bigref graph si threads [maxdegree maxk steps]");
 int th=stoi(argv[3]);ensure(th>=1&&th<=16,"threads");int si=stoi(argv[2]);seedOf(si);
 e08::run(argv[1],si,th,argc>4?stoul(argv[4]):10,argc>5?stoul(argv[5]):20000,argc>6?stoul(argv[6]):2000);
 return 0;
}catch(exception&e){cerr<<e.what()<<endl;return 2;}
#endif
