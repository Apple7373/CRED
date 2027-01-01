#include "raw.hpp"
using namespace run14;
// Monotone radix queue. The distance comparisons and all edge additions use 64 bits.
struct Radix{
 using Item=pair<Z,U>;
 array<vector<Item>,65> a;
 Z last=0;size_t cnt=0;
 void reset(){last=0;cnt=0;for(auto&v:a)v.clear();}
 static int slot(Z x){return x?64-__builtin_clzll(x):0;}
 void push(Z d,U v){a[slot(last^d)].emplace_back(d,v);++cnt;}
 Item pop(){
  if(a[0].empty()){
    int j=1;while(a[j].empty())++j;
    Z m=~Z(0);for(auto x:a[j])m=min(m,x.first);last=m;
    for(auto x:a[j])a[slot(last^x.first)].push_back(x);
    a[j].clear();
  }
  auto x=a[0].back();a[0].pop_back();--cnt;return x;
 }
};
struct Oracle{
 const CSR& c;vector<Z> dist;Ids dirty;Radix heap;Z settled=0;
 explicit Oracle(const CSR& c):c(c),dist(c.n+1,~Z(0)){}
 template<class F>void go(U start,F collect){
   heap.reset();dist[start]=0;dirty.push_back(start);heap.push(0,start);Z bound=~Z(0);
   while(heap.cnt){
    auto[d,v]=heap.pop();if(d>bound)break;if(dist[v]!=d)continue;++settled;
    if(collect(v,d))bound=d;
    if(d==bound)continue;
    for(U i=c.off[v];i<c.off[v+1];i++){
     auto e=c.edges[i];Z nd=d+e.w;Z &t=dist[e.v];
     if(nd<t){if(t==~Z(0))dirty.push_back(e.v);t=nd;heap.push(nd,e.v);}
    }
   }
   for(U v:dirty)dist[v]=~Z(0);
   dirty.clear();
 }
};
struct Stream{
 U k;string path;vector<Hit> hits;Ids bytes;
 void add(U v,Z d){
   if(hits.size()>=k&&hits.back().first<d)return;
   if(d>=UINT32_MAX)throw runtime_error("distance too large");
   hits.emplace_back(U(d),v);
 }
 void finish(U q){
   if(hits.size()<k)throw runtime_error("insufficient reachable vertices");
   sort(hits.begin(),hits.end());bytes.push_back(q);bytes.push_back(hits.size());
   for(auto [d,v]:hits){bytes.push_back(v);bytes.push_back(d);}hits.clear();
 }
 void save(){savefile(stats_path(path),bytes);}
};
void checks(const CSR& c,string g,int si,int den,string op){
 string path=folder(g,si,den),prefix=results(g,si,den);
 auto oe=readfile<U>(path+"obj.bin");auto actions=readfile<I>(path+op+".bin");auto ask=readfile<U>(path+op+".q");
 ensure(ask.size()==actions.size(),"query count");vector<uint8_t> live(c.n+1);
 for(auto v:oe){ensure(v&&v<=c.n&&!live[v],"bad member");live[v]=1;}
 U limit=(den==1000&&op=="pair"&&(g=="USA"||g=="CTR"||g=="LKS"))?40:20;
 Stream out{limit,prefix+op+".gold"};
 if(filesystem::exists(out.path))return;
 auto st=tick();Oracle z(c);
 for(size_t i=0;i<actions.size();++i){
  U x=abs(actions[i]);ensure(x&&x<=c.n&&live[x]!=(actions[i]>0),"bad edit");live[x]=actions[i]>0;
  for(U q:{ask[i],x}){
    z.go(q,[&](U v,Z d){if(live[v])out.add(v,d);return out.hits.size()>=limit;});out.finish(q);
  }
 }
 out.save();cout<<g<<' '<<si<<' '<<den<<' '<<op<<" q="<<2*actions.size()<<" settled="<<z.settled<<" sec="<<(tick()-st)/1e9<<endl;
}
void statics(const CSR& c,string g,int si){
 int ds[]={10000,1000,100,10};
 array<Stream,4> out;bool done=true;
 for(int j=0;j<4;j++){out[j].k=j==1?40:20;out[j].path=results(g,si,ds[j])+"q.gold";if(!filesystem::exists(out[j].path))done=false;}
 if(done)return;
 auto st=tick();auto ask=readfile<U>(folder(g,si)+"q.bin");vector<uint8_t> live(c.n+1,4);
 Ids prev;
 for(int j=0;j<4;++j){
  auto ids=readfile<U>(folder(g,si,ds[j])+"obj.bin");
  ensure(ids.size()==c.n/ds[j]&&equal(prev.begin(),prev.end(),ids.begin()),"non-nested objects");
  for(size_t i=prev.size();i<ids.size();i++){auto x=ids[i];ensure(x>=1&&x<=c.n&&live[x]==4,"id");live[x]=j;}
  prev.swap(ids);
 }
 Oracle z(c);
 for(size_t i=1000;i<ask.size();++i){
  U q=ask[i];
  z.go(q,[&](U v,Z d){
    int l=live[v];for(int j=l;j<4;++j)out[j].add(v,d);
    return out[0].hits.size()>=20&&out[1].hits.size()>=40&&out[2].hits.size()>=20&&out[3].hits.size()>=20;
  });
  for(auto&o:out)o.finish(q);
 }
 for(auto&o:out)o.save();
 cout<<g<<' '<<si<<" static q="<<ask.size()-1000<<" settled="<<z.settled<<" sec="<<(tick()-st)/1e9<<endl;
}
int main(int argc,char**argv)try{
 string g=argv[1];int si=stoi(argv[2]);CSR c(g);
 for(int i=3;i<argc;i++){string what=argv[i];if(what=="q")statics(c,g,si);else{auto p=what.find(':');checks(c,g,si,stoi(what.substr(0,p)),what.substr(p+1));}}
}catch(exception&e){cerr<<e.what()<<endl;return 1;}
