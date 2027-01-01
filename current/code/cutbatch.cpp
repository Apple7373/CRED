#include "bench2.hpp"
#include "life14.inc"
#include <malloc.h>
namespace run14{
namespace lc=lab::lifecycle;
struct CutService{
 Static info;lc::Store store;lc::Logs z;
#ifdef LC_CTLD
 std::unique_ptr<CTLD::LKNN> x;
 Z object_file=0;
 string label(){return "ctld";}
#else
 std::unique_ptr<lc::Index> x;
 string label(){return "ticket";}
#endif
 void start(string g){
   Z t=tick();
   auto graph=lab::load_graph(env("R14_GRAPH_DIR","graphs")+"/USA-road-d."+g+".gr");info.N=graph.size()-1;info.read_ns=tick()-t;
   auto b=heap();cerr<<"READ "<<g<<" n="<<info.N<<" t="<<info.read_ns/1e9<<endl;
   t=tick();Z constructed=t;store.construct(graph,g,z);info.prep_ns=tick()-t;if(!env("R14_STAGES").empty())cerr<<"STRUCT "<<constructed<<" "<<constructed+info.prep_ns<<endl;
   if(measured()){
#ifdef LC_CTLD
     info.static_b=store.measured+z.flat;
     info.extra_b=heap()-b-store.measured;
#else
     info.static_b=heap()-b;
#endif
   }
   lab::Graph().swap(graph);
   ostringstream d;d<<setprecision(12)<<"core="<<z.core<<" order="<<z.order<<" peel="<<z.peel<<" convert="<<z.convert<<" cut="<<z.cut<<" labels="<<z.labels<<" project="<<z.project<<" extra="<<info.extra_b;
   info.details=d.str();malloc_trim(0);
 }
 void init(const Dataset&p){
#ifdef LC_CTLD
   lc::Quiet quiet;lab::Scratch f;
   fprintf(f.fp,"%zu\n",p.ids.size());for(auto v:p.ids)fprintf(f.fp,"%u\n",v);rewind(f.fp);
   const bool reuse=(p.operation!="q"&&p.operation!="init"&&p.operation!="space"&&!measured());
   string cached=env("R14_CACHE_PATH","run/loaded-"+to_string(getppid()))+"/"+p.dir+"author.knn";
   const bool hit=reuse&&filesystem::is_regular_file(cached);
   if(!hit){
    CTLD::LKNN a(info.N+2,store.height,f.fp);a.MAX_K=p.k;a.cn=store.cn;
    a.lknn_inference(*store.tree,store.bu);a.write_knn(f.path,info.N);
   }
   rewind(f.fp);
   x=make_unique<CTLD::LKNN>(info.N+3,store.height,f.fp);x->MAX_K=p.k;
   string load=hit?cached:f.path;
   x->read_knn(load,*store.tree);
   object_file=filesystem::file_size(load);
   if(!hit&&!measured()&&env("R14_CACHE")=="1"&&p.d==1000&&(p.k<=40||env("R14_CACHE_BIG")=="1")){
     stats_path(cached);
     if(!filesystem::exists(cached)){durable(f.path);filesystem::rename(f.path,cached);durable(filesystem::path(cached).parent_path().string());}
   }
#else
   x=make_unique<lc::Index>(*store.c,*store.tbl,p.ids);x->prepare(p.k);
#endif
 }
 U query(U v,U*out,U k){
#ifdef LC_CTLD
   auto a=x->query_heap(v,k,*store.tree);if(a.size()==k)copy(a.begin(),a.end(),out);
#else
   auto a=x->ask(v,k);if(a.size()==k)for(U i=0;i<k;i++)out[i]=a[i].second;
#endif
   return a.size();
 }
 void change(I u){
#ifdef LC_CTLD
  if(u>0)x->insert_candidate(u,*store.tree);else x->delete_candidate(-u,*store.tree,store.height);
#else
  x->change(u>0?'i':'d',abs(u));
#endif
 }
 bool live(U v){
#ifdef LC_CTLD
  return x->candidates[v];
#else
  return bool(x->address[v].pos[0]);
#endif
 }
 void finish(){}
 Z blob(){
#ifdef LC_CTLD
   return object_file;
#else
   return 0;
#endif
 }
};
}
int main(int argc,char**argv)try{return run14::execute<run14::CutService>(argc,argv);}catch(std::exception&e){std::cerr<<e.what()<<std::endl;return 2;}
