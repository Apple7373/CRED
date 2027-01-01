// Offline verifier only: one graph, independent Dijkstra streams. No measured algorithm is run.
#define main oracle_reference_main
#include "oracle14.cpp"
#undef main
using namespace run14;
using Outputs=array<Stream,4>;
const int denoms[]={10000,1000,100,10};
struct Offline {
 const CSR& c;string g;int s,nthr;
 string dest(int d,string op){return (getenv("R14_REFDIR")?string(getenv("R14_REFDIR"))+"/":"")+results(g,s,d)+op+".gold";}
 bool usable(const string& f){return filesystem::is_regular_file(f)&&filesystem::file_size(f)>0;}
 template<class F> void divide(string what,int streams,size_t count,Outputs &output,F task){
  Z t=tick(),pop=0;vector<Outputs> a(nthr);
  vector<future<Z>> fs;
  for(int i=0;i<nthr;++i){
   for(int j=0;j<streams;++j)a[i][j].k=output[j].k;
   fs.push_back(async(launch::async,[&,i]{
    Oracle z(c);task(z,a[i],i*count/nthr,(i+1)*count/nthr);return z.settled;
   }));
  }
  for(auto& f:fs)pop+=f.get();
  for(int j=0;j<streams;++j){
   auto& p=output[j];size_t total=0;for(auto&r:a)total+=r[j].bytes.size();
   if(total<count*(2+2*p.k))throw runtime_error("short gold");
   p.bytes.reserve(total);for(auto& r:a){auto& b=r[j].bytes;p.bytes.insert(p.bytes.end(),b.begin(),b.end());Ids().swap(b);}
   if(usable(p.path))ensure(readfile<U>(p.path)==p.bytes,"reference mismatch "+p.path);else p.save();
  }
  cout<<g<<" "<<s<<" "<<what<<" rows="<<count<<" threads="<<nthr<<" pop="<<pop<<" sec="<<(tick()-t)/1e9<<endl;
 }
 void query(){
  Outputs o;bool done=true;
  for(int j=0;j<4;++j){o[j].path=dest(denoms[j],"q");o[j].k=(j==1?40:20);if(!usable(o[j].path))done=false;}
  if(done)return;
  auto q=readfile<U>(folder(g,s)+"q.bin");ensure(q.size()==11000,"query count");
  vector<uint8_t> level(c.n+1,4);Ids prev;
  for(int j=0;j<4;++j){
    auto ids=readfile<U>(folder(g,s,denoms[j])+"obj.bin");
    ensure(ids.size()==c.n/denoms[j]&&equal(prev.begin(),prev.end(),ids.begin()),"not nested");
    for(size_t k=prev.size();k<ids.size();k++){U x=ids[k];ensure(x&&x<=c.n&&level[x]==4,"membership");level[x]=j;}
    ids.swap(prev);
  }
  divide("q",4,10000,o,[&](Oracle& z, Outputs& b,size_t lo,size_t hi){
   for(size_t it=lo+1000;it<hi+1000;it++){
    auto src=q[it];ensure(src&&src<=c.n,"source");
    z.go(src,[&](U v,Z d){
      for(int j=level[v];j<4;j++)b[j].add(v,d);
      return b[0].hits.size()>=20&&b[1].hits.size()>=40&&b[2].hits.size()>=20&&b[3].hits.size()>=20;
    });
    for(auto&j:b)j.finish(src);
   }
  });
 }
 void dynamic(int d,string op){
  auto path=folder(g,s,d);
  Outputs out;auto& v=out[0];v.path=dest(d,op);
  if(usable(v.path))return;
  auto ids=readfile<U>(path+"obj.bin");auto edit=readfile<I>(path+op+".bin");auto q=readfile<U>(path+op+".q");
  ensure(edit.size()==q.size(),"request count");
  v.k=d==1000&&op=="pair"&&(g=="USA"||g=="CTR"||g=="LKS")?40:20;
  divide(to_string(d)+":"+op,1,2*edit.size(),out,[&](Oracle& z,Outputs& b,size_t lo,size_t hi){
    vector<uint8_t> live(c.n+1);for(auto x:ids){ensure(x&&x<=c.n&&!live[x],"initial");live[x]=1;}
    auto change=[&](size_t i){U x=abs(edit[i]);ensure(x&&x<=c.n&&live[x]!=(edit[i]>0),"edit");live[x]=edit[i]>0;};
    for(size_t i=0;i<(lo+1)/2;i++)change(i);
    Stream& a=b[0];
    for(size_t it=lo;it<hi;it++){
     auto i=it/2;if(!(it&1))change(i);
     U src=(it&1)?U(abs(edit[i])):q[i];ensure(src&&src<=c.n,"query");
     z.go(src,[&](U x,Z d){if(live[x])a.add(x,d);return a.hits.size()>=a.k;});
     a.finish(src);
    }
  });
 }
};
int main(int argc,char**argv)try{
 if(argc<5)throw runtime_error("ref14 threads G si[:si...] q 1000:mix ...");
 int threads=stoi(argv[1]);string g=argv[2],s=argv[3];ensure(threads>=1&&threads<=16,"threads");CSR graph(g);
 replace(s.begin(),s.end(),':',' ');istringstream is(s);int si;
 vector<int> list;while(is>>si){seedOf(si);list.push_back(si);}
 for(int i=4;i<argc;i++)for(int a:list){
  Offline ref{graph,g,a,threads};string arg=argv[i];
  if(arg=="q")ref.query();else{auto pos=arg.find(':');ensure(pos!=string::npos,"task");ref.dynamic(stoi(arg.substr(0,pos)),arg.substr(pos+1));}
 }
 return 0;
}catch(exception& e){cerr<<e.what()<<endl;return 2;}
