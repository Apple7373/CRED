#pragma once
#include <bits/stdc++.h>
#include <sys/resource.h>

namespace lab {
using namespace std;
using V = uint32_t;
using D = uint32_t;
using Hit = pair<D,V>; // (distance, original object id), ascending
using Answer = vector<Hit>;
constexpr D INF = numeric_limits<D>::max() >> 1;
struct Edge { V v; D w; };
using Graph = vector<vector<Edge>>; // 1-based ids, including in the core
static void check(bool ok, const string& why) {
    if (!ok) throw runtime_error(why);
}
static double now(){
    return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();
}
static long peak_kb(){ rusage u{}; getrusage(RUSAGE_SELF,&u); return u.ru_maxrss; }
static string dataset(const string& code){ return "../../datasets/USA-road-d."+code+".gr"; }
static string objfile(const string& code, const string& density){
    return "../../obj/"+code+"-d.gr."+density+".obj";
}
static Graph load_graph(const string& path) {
    FILE* in=fopen(path.c_str(),"r"); check(in,"cannot open "+path);
    char buf[512]; Graph g; unsigned n=0; uint64_t arcs=0,declared=0;
    auto put=[&](V x,V y,D w){
        for(auto& e:g[x]) if(e.v==y){e.w=min(e.w,w);return;}
        g[x].push_back({y,w});
    };
    while(fgets(buf,sizeof(buf),in)){
        if(buf[0]=='p'){
            check(sscanf(buf,"p sp %u %" SCNu64,&n,&declared)==2,"bad header");
            g.resize(n+1);
        } else if(buf[0]=='a'){
            V u,v; D w;
            check(sscanf(buf,"a %u %u %u",&u,&v,&w)==3 && u>0 && u<=n && v>0 && v<=n && w>0 && w<INF,"bad arc");
            arcs++;
            if(u!=v){put(u,v,w);put(v,u,w);}
        }
    }
    fclose(in); check(n && arcs==declared,"arc count mismatch");
    return g;
}

// Only for populating object-independent geometry from a local snapshot.
struct ArchiveLoad {};
struct Core {
    explicit Core(ArchiveLoad) {}
    vector<V> par,root,id,orig,peeled;
    vector<D> step,offset;
    Graph g;
    Core(const Graph& full, bool contract) {
        const V n=full.size()-1;
        par.resize(n+1);root.resize(n+1);id.resize(n+1);
        step.resize(n+1);offset.resize(n+1);
        vector<int> degree(n+1); queue<V> todo;
        for(V u=1;u<=n;u++){
            par[u]=root[u]=u;
            degree[u]=int(full[u].size());
            if(contract && degree[u]==1)todo.push(u);
        }
        // A tree component always retains one vertex, including a two-vertex tree.
        while(!todo.empty()){
            V u=todo.front();todo.pop();
            if(degree[u]!=1)continue;
            for(auto e:full[u]) if(degree[e.v]>=0){
                par[u]=e.v;step[u]=e.w;degree[u]=-1;peeled.push_back(u);
                if(--degree[e.v]==1)todo.push(e.v);
                break;
            }
        }
        orig.push_back(0);
        for(V u=1;u<=n;u++)if(par[u]==u){id[u]=orig.size();orig.push_back(u);}
        for(auto it=peeled.rbegin();it!=peeled.rend();++it){
            V x=*it;root[x]=root[par[x]];id[x]=id[par[x]];
            check(uint64_t(step[x])+offset[par[x]]<INF,"tree distance overflows");offset[x]=step[x]+offset[par[x]];
        }
        g.resize(orig.size());
        for(V i=1;i<orig.size();i++)for(auto e:full[orig[i]])if(e.v==root[e.v])g[i].push_back({id[e.v],e.w});
    }
};
struct CutMeta{
    uint64_t part; uint32_t depth,level; // depth = number of strictly higher vertices (including earlier vertices in the same cut)
};
static vector<CutMeta> read_order(string path, size_t n){
    ifstream f(path,ios::binary); uint64_t m=0; f.read((char*)&m,8);
    check(m==n,"missing or incorrect order: "+path);
    vector<CutMeta> r(n+1);
    f.read((char*)r.data(),r.size()*sizeof(CutMeta));check(bool(f),"truncated order");return r;
}
struct Work {
    vector<char> active;
    vector<V> objs,qs;
    vector<pair<char,V>> updates;
    Work(V n,const string& code,string density,int qn,int un,uint64_t seed=20261212,const Graph* full=nullptr){
        check(qn>0 && un>=0,"invalid workload sizes");
        active.assign(n+1,0);
        mt19937_64 gen(seed);
        ifstream f(objfile(code,density));
        if (f && seed==20261212) {
            V m,v,lines=0;f>>m;
            while(f>>v) {
                ++lines;check(v && v<=n,"invalid object");
                if(!active[v]){objs.push_back(v);active[v]=1;}
            }
            check(lines==m && m<n,"object count mismatch");
            // NY, theta=.1 in this checkout contains 1,256 duplicate occurrences.
            // Keep the original set; sample distinct replacements deterministically.
            mt19937_64 r(seed+313);
            while(objs.size()<m){V v=1+r()%n;if(!active[v]){active[v]=1;objs.push_back(v);}}
        } else {
            size_t m=max<size_t>(1,floor(n*stod(density)));
            check(m<n,"bad density");
            mt19937_64 r(seed+313);
            while(objs.size()<m){V v=1+r()%n;if(!active[v]){active[v]=1;objs.push_back(v);}}
        }
        for(int i=0;i<qn;i++)qs.push_back(1+gen()%n);
        const string pattern=getenv("TRACE")?getenv("TRACE"):"uniform";
        vector<V> region;
        if(pattern=="cluster" || pattern=="hot"){
            // Eight Voronoi seeds. Stop multi-source Dijkstra after a fixed
            // number of vertices, independent of the index or its cut tree.
            check(full!=nullptr,"clustered workloads need the original graph");
            fill(active.begin(),active.end(),0);size_t m=objs.size();objs.clear();
            vector<D> dist(n+1,INF);priority_queue<Hit,vector<Hit>,greater<Hit>> pq;
            mt19937_64 source(seed+1001);
            for(int i=0;i<8;i++){V x=1+source()%n;if(dist[x]){dist[x]=0;pq.emplace(0,x);}}
            size_t limit=min<size_t>(n,max<size_t>(4*m,n/10));
            while(!pq.empty() && region.size()<limit){
                auto [d,x]=pq.top();pq.pop();if(d!=dist[x])continue;
                region.push_back(x);
                for(auto [v,w]:(*full)[x])if(d+w<dist[v]){dist[v]=d+w;pq.emplace(d+w,v);}
            }
            check(region.size()>m,"cluster too small");
            shuffle(region.begin(),region.end(),source);
            for(size_t i=0;i<m;i++){active[region[i]]=1;objs.push_back(region[i]);}
            if(pattern=="hot")for(auto& x:qs)x=region[source()%region.size()];
        }else check(pattern=="uniform" || pattern=="move" || pattern=="drain" ||
                   pattern=="toggle" || pattern=="insert" || pattern=="delete","invalid TRACE");
        auto state=active;auto pool=objs;
        check(!pool.empty() && pool.size()<n && un%2==0,"invalid workload");
        if(pattern=="toggle" || pattern=="insert" || pattern=="delete"){
            // Uniform valid vertex toggle is also the law of drawing
            // (vertex, operation) uniformly and rejecting invalid pairs.
            check(pattern!="insert" || size_t(un)+pool.size()<=n,"too many insertions");
            check(pattern!="delete" || size_t(un)<=pool.size(),"too many deletions");
            for(int i=0;i<un;i++){
                V x=1+gen()%n;
                if(pattern=="delete"){
                    size_t j=gen()%pool.size();x=pool[j];pool[j]=pool.back();pool.pop_back();
                }else if(pattern=="insert")while(state[x])x=1+gen()%n;
                updates.emplace_back(state[x]?'d':'i',x);state[x]=!state[x];
            }
            return;
        }
        if(pattern=="drain"){
            // Coherent waves of deletions and refills, down to at most 5%
            // or 41 objects, allowing comparison up to k=40 on NY at .001.
            const size_t low=min(pool.size()-1,max<size_t>(41,pool.size()/20));
            while(updates.size()<size_t(un)){
                size_t z=min(pool.size()-low,(un-updates.size())/2);
                for(size_t i=0;i<z;i++){
                    size_t pos=gen()%pool.size();V x=pool[pos];pool[pos]=pool.back();pool.pop_back();
                    updates.emplace_back('d',x);state[x]=0;
                }
                for(size_t i=0;i<z;i++){
                    V x;do{x=1+gen()%n;}while(state[x]);
                    updates.emplace_back('i',x);pool.push_back(x);state[x]=1;
                }
            }
            return;
        }
        for(int i=0;i<un/2;i++){
            size_t pos=gen()%pool.size();
            V old=pool[pos],x=0;
            if(pattern=="move"){
                check(full!=nullptr,"local moves need the original graph");
                unsigned count=0;
                for(auto a:(*full)[old])if(!state[a.v] && gen()%(++count)==0)x=a.v;
            }
            if(!x)do{x=region.empty()?1+gen()%n:region[gen()%region.size()];}while(state[x]);
            updates.emplace_back('d',old);updates.emplace_back('i',x);
            state[old]=0;state[x]=1;pool[pos]=x;
        }
    }
};
struct Dijkstra {
    vector<D> dist; vector<V> touched;
    explicit Dijkstra(size_t n):dist(n+1,INF){}
    Answer run(const Graph& g,V q,const vector<char>& active,int k){
        for(V v:touched)dist[v]=INF;
        touched.clear();
        priority_queue<Hit,vector<Hit>,greater<Hit>> pq;
        pq.emplace(0,q);dist[q]=0;touched.push_back(q);Answer res;
        while(!pq.empty() && (int)res.size()<k){
            auto [d,x]=pq.top();pq.pop();if(d!=dist[x])continue;
            if(active[x])res.emplace_back(d,x);
            for(auto [y,w]:g[x]) if(d+w<dist[y]){
                if(dist[y]==INF)touched.push_back(y);
                dist[y]=d+w;pq.emplace(d+w,y);
            }
        }
        return res;
    }
};
struct Times{
    vector<double> us;
    void add(double t){us.push_back(t*1e6);}
    double mean()const{return accumulate(us.begin(),us.end(),0.0)/max(size_t(1),us.size());}
    double variance()const{
        const double m=mean();double s=0;
        for(double x:us)s+=(x-m)*(x-m);
        return s/max<size_t>(1,us.size());
    }
    double quant(double q)const{
        if(us.empty())return 0.;auto a=us;size_t p=size_t((a.size()-1)*q);
        nth_element(a.begin(),a.begin()+p,a.end());return a[p];
    }
};
static uint64_t hash_id(uint64_t prev, V id){return (prev^id)*1099511628211ULL;}
inline double env_double(const char* name,double def){return getenv(name)?atof(getenv(name)):def;}
inline int env_int(const char* name,int def){return getenv(name)?atoi(getenv(name)):def;}
} // namespace lab
