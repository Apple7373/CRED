#pragma once
#include "base.hpp"
namespace lab {
// Eliminate bounded-size interiors whose final component touches at most
// D surviving vertices. A filled edge records a path, not its weight.
// The original graph, including any long alternative roads, is retained
// when computing all metric rows.
struct BoundedInterior{
    vector<unsigned char> is_port;
    vector<V> ports;
    size_t count=0,max_mass=0,blocked=0;
    explicit BoundedInterior(const Graph& g,V degree,V volume):is_port(g.size(),1){
        V n=g.size()-1;
        check(degree<=12&&volume>0,"bad interior bounds");
        if(degree==0){ports.resize(n);iota(ports.begin(),ports.end(),1);return;}
        vector<vector<V>> adj(n+1);
        vector<V> parent(n+1),mass(n+1,1),age(n+1);
        vector<unsigned char> frozen(n+1);
        vector<deque<pair<V,V>>> queues(degree+1);
        auto push=[&](V u){
            ++age[u];auto d=adj[u].size();
            if(!frozen[u]&&d<=degree)queues[d].emplace_back(u,age[u]);
        };
        for(V x=1;x<=n;x++){
            parent[x]=x;
            adj[x].reserve(g[x].size());
            for(auto e:g[x])adj[x].push_back(e.v);
            push(x);
        }
        auto root=[&](V x){
            while(x!=parent[x]){parent[x]=parent[parent[x]];x=parent[x];}
            return x;
        };
        vector<V> touched;
        while(true){
            V d=0;while(d<=degree&&queues[d].empty())++d;
            if(d>degree)break;
            auto [x,v]=queues[d].front();queues[d].pop_front();
            if(v!=age[x]||frozen[x]||!is_port[x])continue;
            V total=1;touched.clear();
            for(auto [u,_]:g[x])if(!is_port[u]){
                V r=root(u);
                if(find(touched.begin(),touched.end(),r)==touched.end()){total+=mass[r];touched.push_back(r);}
            }
            // Previously removed components can only grow and merge.
            if(total>volume){frozen[x]=1;++blocked;continue;}
            is_port[x]=0;++count;max_mass=max<size_t>(max_mass,total);mass[x]=total;
            for(V p:touched)parent[p]=x;
            for(V a:adj[x]){
                auto& row=adj[a];auto it=find(row.begin(),row.end(),x);
                if(it==row.end())throw logic_error("missing reverse edge");
                *it=row.back();row.pop_back();
                for(V b:adj[x])if(a!=b&&find(row.begin(),row.end(),b)==row.end())row.push_back(b);
                push(a);
            }
            vector<V>().swap(adj[x]);
        }
        for(V x=1;x<=n;x++)if(is_port[x])ports.push_back(x);
    }
};

struct PrefixMap {
    using Key=uint64_t;
    static constexpr Key end=UINT64_MAX;
    static Key key(D d,V v){return (uint64_t(d)<<32)|v;}
    struct Source{uint64_t start=0;V size=0;V first=0;V count=0;};
    struct Door{V index;D cost;};
    vector<Key> rank,inside;
    vector<Source> src;
    vector<Door> exits;
    V n,length,degree,volume;
    size_t max_volume=0,doors=0,anchors=0,blocked=0,explored=0;
    double plan_s=0,local_s=0,rank_s=0;
    struct Walk{
        vector<D> dist;
        vector<V> touched;
        vector<Key> pq;
        size_t visits=0;
        explicit Walk(V n):dist(n+1,INF){}
        void reset(V x){
            for(V v:touched)dist[v]=INF;
            touched.clear();pq.clear();
            dist[x]=0;touched.push_back(x);pq.push_back(key(0,x));
        }
        template<class Emit>void run(const Graph& g,V root,const vector<unsigned char>* terminals,Emit emit){
            reset(root);
            while(!pq.empty()){
                pop_heap(pq.begin(),pq.end(),greater<Key>());
                Key k=pq.back();pq.pop_back();V x=V(k);D d=D(k>>32);
                if(d!=dist[x])continue;
                ++visits;
                bool stop=terminals&&(*terminals)[x];
                if(!emit(k,stop))break;
                if(stop)continue;
                for(auto [u,w]:g[x]){
                    if(d+w>=dist[u])continue;
                    if(dist[u]==INF)touched.push_back(u);
                    dist[u]=d+w;pq.push_back(key(d+w,u));
                    push_heap(pq.begin(),pq.end(),greater<Key>());
                }
            }
        }
    };
    size_t bytes()const{return sizeof(*this)+src.capacity()*sizeof(Source)+(rank.capacity()+inside.capacity())*8+exits.capacity()*sizeof(Door);}
    PrefixMap(const Graph& g,V length=384,V degree=2,V volume=48,V threads=1)
      :n(g.size()-1),length(length),degree(degree),volume(volume){
        check(length>0&&length<INT_MAX&&threads&&threads<=64,"invalid prefix shape");
        double t=now();
        BoundedInterior plan(g,degree,volume);
        max_volume=plan.max_mass;anchors=plan.ports.size();blocked=plan.blocked;
        plan_s=now()-t;t=now();
        src.resize(n+1);
        for(V j=0;j<anchors;j++){
            auto& a=src[plan.ports[j]];a.start=j;a.count=0;
        }
        if(degree){
            Walk walk(n);
            for(V q=1;q<=n;q++)if(!plan.is_port[q]){
                auto& a=src[q];
                a.start=inside.size();a.first=exits.size();
                walk.run(g,q,&plan.is_port,[&](Key k,bool door){
                    if(door){exits.push_back({V(src[V(k)].start),D(k>>32)});++a.count;}
                    else{inside.push_back(k);++a.size;}
                    return true;
                });
                if(a.count>degree||a.size>volume||!a.size)throw logic_error("invalid interior");
                doors=max<size_t>(doors,a.count);
                if(exits.size()>=UINT32_MAX)throw overflow_error("prefix exit address overflow");
            }
            inside.shrink_to_fit();exits.shrink_to_fit();explored=walk.visits;
        }
        local_s=now()-t;t=now();
        if(anchors&&(length+1)>rank.max_size()/anchors)throw length_error("too many prefix items");
        rank.assign(size_t(length+1)*anchors,end);
        atomic<V> next=0;vector<thread> jobs;vector<exception_ptr> errors(threads);
        vector<uint64_t> work(threads);
        auto build=[&](V task){
            try{
                Walk walk(n);
                while(true){
                    V lo=next.fetch_add(128);if(lo>=anchors)break;
                    for(V j=lo;j<min<size_t>(lo+128,anchors);j++){
                        V count=0;Key* out=rank.data()+size_t(length+1)*j;
                        walk.run(g,plan.ports[j],nullptr,[&](Key k,bool){
                            out[count++]=k;return count<=length;
                        });
                    }
                }
                work[task]=walk.visits;
            }catch(...){errors[task]=current_exception();}
        };
        for(V j=1;j<threads;j++)jobs.emplace_back(build,j);
        build(0);for(auto& z:jobs)z.join();
        for(auto& e:errors)if(e)rethrow_exception(e);
        explored+=accumulate(work.begin(),work.end(),uint64_t(0));
        rank_s=now()-t;
    }
};

// A single dynamic membership bitmap. Ordered prefixes and local rows
// never change. The first unseen tuple (distance,id) is an exact guard.
struct PrefixIndex{
    using Key=PrefixMap::Key;
    static constexpr Key end=PrefixMap::end;
    const PrefixMap& p;
    vector<uint64_t> bits;
    vector<V> epoch;V stamp=0;
    size_t posts=0;
    struct Stats{size_t attempts=0,complete=0,single=0,inspected=0,pops=0,duplicates=0;};
    explicit PrefixIndex(const PrefixMap& m,const vector<V>& objs)
     :p(m),bits((m.n+64ull)/64),epoch(m.degree?size_t(m.n)+1:0){
        for(auto x:objs)change('i',x);
    }
    bool live(V x)const{return (bits[x>>6]>>(x&63))&1u;}
    void change(char op,V x){
        if(!x||x>p.n||(op!='i'&&op!='d'))throw invalid_argument("bad change");
        if(live(x)==(op=='i'))throw logic_error("invalid state change");
        bits[x>>6]^=1ull<<(x&63);
        if(op=='i')++posts;else --posts;
    }
    size_t bytes()const{return p.bytes()+sizeof(*this)+bits.capacity()*8+epoch.capacity()*4;}
    struct Cursor{
        const Key* next;const Key* last;Key extra,hit;
    };
    template<bool Track=false>bool attempt(V q,V k,Answer& out,Stats* log=nullptr,V budget=UINT32_MAX){
        if(!q||q>p.n||!k)throw invalid_argument("bad request");
        if constexpr(Track)++log->attempts;
        V limit=min(p.length,budget);
        out.clear();if(!posts){if constexpr(Track)++log->complete;return true;}
        out.reserve(min<size_t>(posts,min<V>(k,1024)));
        auto& s=p.src[q];size_t stride=size_t(p.length)+1;
        if(!s.size){
            if constexpr(Track)++log->single;
            auto v=p.rank.data()+stride*s.start;
            for(V j=0;j<limit&&v[j]!=end;j++){
                if constexpr(Track)++log->inspected;
                if(live(V(v[j]))){out.emplace_back(D(v[j]>>32),V(v[j]));if(out.size()==k)break;}
            }
            bool done=out.size()==k||out.size()==posts||v[limit]==end;
            if constexpr(Track)log->complete+=done;
            return done;
        }
        if(++stamp==0){fill(epoch.begin(),epoch.end(),0);++stamp;}
        Key guard=end;
        array<Cursor,13> active;
        V count=0;
        auto advance=[&](Cursor& a){
            a.hit=end;
            while(a.next!=a.last&&*a.next!=end){
                if constexpr(Track)++log->inspected;
                auto u=*a.next++;
                if(live(V(u))){a.hit=u+a.extra;break;}
            }
        };
        auto add=[&](const Key* v,V size,Key extra){
            auto& a=active[count++];a={v,v+size,extra,end};advance(a);
        };
        add(p.inside.data()+s.start,s.size,0);
        for(V j=s.first;j<s.first+s.count;j++){
            auto link=p.exits[j];Key extra=Key(link.cost)<<32;
            const Key* v=p.rank.data()+stride*link.index;
            add(v,limit,extra);
            if(v[limit]!=end)guard=min(guard,v[limit]+extra);
        }
        while(out.size()<k){
            V pos=0;for(V j=1;j<count;j++)if(active[j].hit<active[pos].hit)pos=j;
            auto z=active[pos].hit;
            if(z>=guard){
                if(guard!=end)return false;
                break;
            }
            if constexpr(Track)++log->pops;
            if(epoch[V(z)]!=stamp){
                epoch[V(z)]=stamp;out.emplace_back(D(z>>32),V(z));
                if(out.size()==k||out.size()==posts)break;
            }else if constexpr(Track)++log->duplicates;
            advance(active[pos]);
        }
        if constexpr(Track)++log->complete;
        return true;
    }
};
} // namespace lab
