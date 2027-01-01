#pragma once
#if !defined(LAB_FRONTIER)||!defined(LAB_RELAY)
#error Define LAB_RELAY and LAB_FRONTIER for this experiment
#endif
#include "packed_tier.hpp"
#include "relay.hpp"
namespace lab::frontier {
using U=uint64_t;
enum class Method:V {scan,inverse,walk,rim};
inline const string names[]={"scan","inverse","walk","rim"};
struct Network{
    struct At{V arcs,arrivals;};
    vector<At> start;
    vector<Edge> arcs;
    vector<PortalMap::Incidence> arrivals;
    explicit Network(const PortalMap& m){
        for(V i=0;i<m.overlay.size();++i){
            start.push_back({PortalMap::limit(arcs.size()),PortalMap::limit(arrivals.size())});
            arcs.insert(arcs.end(),m.overlay[i].begin(),m.overlay[i].end());
            arrivals.insert(arrivals.end(),m.rev[i].begin(),m.rev[i].end());
        }
        start.push_back({PortalMap::limit(arcs.size()),PortalMap::limit(arrivals.size())});
        start.shrink_to_fit();arcs.shrink_to_fit();arrivals.shrink_to_fit();
    }
    size_t bytes()const{
        return sizeof(*this)+start.capacity()*sizeof(At)+arcs.capacity()*sizeof(Edge)+
               arrivals.capacity()*sizeof(PortalMap::Incidence);
    }
};
// Charge every original ID, including all the folded branches. Eccentricity
// is an upper bound, therefore substituting a larger value is conservative.
struct Envelope{
    vector<vector<D>> radius;
    vector<V> count;
    Envelope(const Core& c,const PortalMap& m):radius(m.cells.size()),count(m.cells.size()){
        vector<D> longest(m.node.size());
        for(V i=1;i<c.id.size();++i){
            auto x=c.id[i];++count[m.node[x].cell];longest[x]=max(longest[x],c.offset[i]);
        }
        for(V b=1;b<m.cells.size();++b)radius[b].resize(m.cells[b].port.size());
        for(V x=1;x<m.node.size();++x){
            auto& rec=m.node[x];auto& z=radius[rec.cell];
            for(V j=0;j<z.size();++j)z[j]=max(z[j],min(INF,longest[x]+m.arm[rec.arm+j]));
        }
    }
};
struct Surface{
    struct Node {V anchor,last_cost,last_edge;};
    struct Row{
        vector<V> seeds;              // initial source portal slots outside
        vector<Node> boundary;        // fixed exact labels, no inward relaxations
        vector<Edge> cost;            // (source port slot, distance)
        vector<Edge> outward;
        V guaranteed=0,inner=0,examined=0,closed=0,whole=0;
        size_t bytes()const{
            return seeds.capacity()*sizeof(V)+boundary.capacity()*sizeof(Node)+
                   (cost.capacity()+outward.capacity())*sizeof(Edge);
        }
    };
    vector<Row> row;
    struct Work{
        const PortalMap& m;
        const Envelope& env;
        relay::Compiler wave;
        vector<V> marker;
        vector<uint8_t> closed,inner;
        vector<V> supply;
        vector<uint8_t> seen;
        Work(const relay::Network& net,const Envelope& e)
         :m(net.m),env(e),wave(net),marker(m.cells.size()),closed(m.cells.size()),inner(m.overlay.size()){}
        void build(V b,D limit,V cap,Row& r){
            const auto& home=m.cells[b];
            V n=home.port.size();
            if(!n||limit==INF)return; // every reachable score is in the near pass
            if(!limit){
                r.seeds.resize(n);iota(r.seeds.begin(),r.seeds.end(),0);
                return;
            }
            wave.active.clear();wave.ball(b,cap);
            V width=(n+7)&~7u;wave.propagate(b,width);
            if(wave.rank_targets(b,n,cap).d!=limit)throw logic_error("frontier radius disagreement");
            r.examined=PortalMap::limit(wave.active.size());
            supply.assign(n,0);
            for(V u:wave.active){
                auto pu=wave.dist.data()+wave.start[u];
                bool all=*max_element(pu,pu+n)<limit;
                for(auto [c,j]:m.rev[u]){
                    if(marker[c]!=b){
                        marker[c]=b;
                        auto& p=m.cells[c].port;seen.assign(n,0);
                        for(V t=0;t<p.size();++t){
                            auto head=wave.start[p[t]];
                            D ext=env.radius[c][t];
                            if(head==SIZE_MAX||ext>=limit)continue;
                            auto a=wave.dist.data()+head;
                            for(V i=0;i<n;++i)if(a[i]<limit-ext)seen[i]=1;
                        }
                        closed[c]=1;
                        for(V i=0;i<n;++i){
                            if(seen[i])supply[i]+=env.count[c];
                            else closed[c]=0;
                        }
                        if(closed[c]){++r.closed;r.whole+=env.count[c];}
                    }
                    if(c!=b&&!closed[c])all=false;
                }
                inner[u]=all;r.inner+=all;
            }
            r.guaranteed=*min_element(supply.begin(),supply.end());
            if(r.guaranteed<r.whole)throw logic_error("inconsistent coverage");
            for(V i=0;i<n;++i)if(!inner[home.port[i]])r.seeds.push_back(i);
            for(V u:wave.active)if(inner[u]){
                size_t begin=r.outward.size();
                for(auto a:m.overlay[u])if(!inner[a.v])r.outward.push_back(a);
                if(r.outward.size()==begin)continue;
                // An omitted source slot has a strictly closer substitute.
                auto p=wave.dist.data()+wave.start[u];V before=V(r.cost.size());
                for(V i=0;i<n;++i){
                    bool replace=false;
                    for(V j=0;j<n;++j)if(p[j]<p[i]&&home.d(i,j)+p[j]==p[i]){replace=true;break;}
                    if(!replace)r.cost.push_back({i,p[i]});
                }
                if(r.cost.size()==before)throw logic_error("lost boundary anchor");
                r.boundary.push_back({u,PortalMap::limit(r.cost.size()),PortalMap::limit(r.outward.size())});
            }
            for(V u:wave.active){wave.start[u]=SIZE_MAX;inner[u]=0;}
            r.cost.shrink_to_fit();r.boundary.shrink_to_fit();r.seeds.shrink_to_fit();r.outward.shrink_to_fit();
        }
    };
    explicit Surface(const Core& c,const Factor& f,V workers=1):row(f.rows.size()){
        const auto& m=f.map;Envelope env(c,m);relay::Network net(m);
        atomic<V> next=1;vector<thread> threads;
        vector<exception_ptr> failures(max(1u,workers));
        auto task=[&](V tid){
            try{
                Work work(net,env);
                for(;;){
                    V b=next.fetch_add(1);if(b>=row.size())break;
                    work.build(b,f.rows[b].stop,f.cap,row[b]);
                }
            }catch(...){failures[tid]=current_exception();next=V(row.size());}
        };
        for(V t=1;t<workers;++t)threads.emplace_back(task,t);
        task(0);for(auto& t:threads)t.join();
        for(auto p:failures)if(p)rethrow_exception(p);
    }
    size_t bytes()const{
        size_t z=sizeof(*this)+row.capacity()*sizeof(Row);
        for(auto& r:row)z+=r.bytes();
        return z;
    }
};

// Active ID hints stay in unused address padding, with no clearing pass.
// A removed ID can re-enter through a different (shorter) witness.
struct Top{
    vector<PackedTier::Address>& address;
    Answer heap;
    V k;
    Top(PackedTier& state,V k):address(state.address),k(k){heap.reserve(min(k,state.posts));}
    D upper()const{return heap.size()==k?heap[0].first:INF;}
    void put(V i,Hit h){heap[i]=h;address[h.second].retained=i;}
    void sink(V i,Hit h){
        while(i<heap.size()/2){
            V child=2*i+1;
            if(child+1<heap.size()&&heap[child]<heap[child+1])++child;
            if(heap[child]<=h)break;
            put(i,heap[child]);i=child;
        }
        put(i,h);
    }
    void offer(U score,V id){
        if(score>=INF)return;
        Hit h{D(score),id};
        if(heap.size()==k&&h>=heap[0])return;
        V i=address[id].retained;
        if(i<heap.size()&&heap[i].second==id){
            if(h<heap[i])sink(i,h);
            return;
        }
        if(heap.size()==k){sink(0,h);return;}
        i=V(heap.size());heap.push_back(h);
        while(i&&heap[(i-1)/2]<h){put(i,heap[(i-1)/2]);i=(i-1)/2;}
        put(i,h);
    }
    Answer finish(){sort(heap.begin(),heap.end());return move(heap);}
};
struct Counts{
    U misses=0,known=0,hubs=0,contacts=0,live=0,offers=0,relax=0,expanded=0,seeds=0,inits=0,settled=0;
    array<U,11> export_row()const{
        return {misses,known,hubs,contacts,live,offers,relax,expanded,seeds,inits,settled};
    }
};
struct Workspace{
    const Network* graph=nullptr;
    const Surface* jump=nullptr;
    vector<Hit> queue;
    vector<V> touched;
    vector<D> label;
    Counts costs;
    Workspace(const Network* g=nullptr,const Surface* s=nullptr):graph(g),jump(s){
        if(g)label.assign(g->start.size()-1,INF);
    }
    size_t bytes()const{
        return sizeof(*this)+queue.capacity()*sizeof(Hit)+touched.capacity()*sizeof(V)+label.capacity()*sizeof(D);
    }
    template<bool Track>void inverse(PackedTier& index,V q,Top& top){
        auto& p=index.address[q];V home=p.cell[0];auto& f=*index.maps.far;
        auto& m=*index.maps.maps[0];auto& a=m.cells[home].port;
        if(a.empty())return;
        auto src=m.arm.data()+p.arm[0];auto& local=f.plans[home];
        U lower=p.shift+*min_element(src,src+a.size());
        for(auto s:f.out[home]){
            if(lower+s.base>top.upper())break;
            U d=U(p.shift)+s.base+local.apply(s.idx,src);
            if(d>top.upper()||d>=INF)continue;
            if constexpr(Track)++costs.hubs;
            for(auto e:f.in[s.other]){
                U base=d+e.base;if(base>top.upper())break;
                if(e.other==home)continue;
                auto& r=index.tier[0].cell[e.other];
                if constexpr(Track){++costs.contacts;costs.live+=r.n;}
                for(V i=1;i<=r.n;++i){
                    auto& z=r.item(i);
                    if(base+z.shift>top.upper())continue;
                    if constexpr(Track)++costs.offers;
                    top.offer(base+z.shift+f.plans[e.other].apply(e.idx,z.vec),z.id);
                }
            }
        }
    }
    template<bool Track>void relax(Top& top,V id,U score){
        if constexpr(Track)++costs.relax;
        if(score>=label[id]||score>top.upper())return;
        if(label[id]==INF)touched.push_back(id);
        label[id]=D(score);
        queue.emplace_back(D(score),id);
        push_heap(queue.begin(),queue.end(),greater<Hit>());
    }
    template<bool Track>void propagate(PackedTier& index,V q,Top& top,bool skip){
        auto& p=index.address[q];V home=p.cell[0];auto& m=*index.maps.maps[0];
        auto& a=m.cells[home].port;if(a.empty())return;
        auto src=m.arm.data()+p.arm[0];auto& net=*graph;
        queue.clear();touched.clear();
        if(skip){
            auto& r=jump->row.at(home);
            V edge=0,cost=0;
            // Every exact boundary mark acts as an absorbing barrier.
            // Its outgoing exterior edges are relaxed exactly once.
            for(auto e:r.boundary){
                D d=INF;
                for(;cost<e.last_cost;++cost){
                    auto t=r.cost[cost];d=min(d,src[t.v]+t.w);
                }
                U base=U(d)+p.shift;
                if(base<INF){
                    label[e.anchor]=D(base);touched.push_back(e.anchor);
                    if(base<=top.upper())for(V z=edge;z<e.last_edge;++z){
                        auto w=r.outward[z];relax<Track>(top,w.v,base+w.w);
                    }
                }
                edge=e.last_edge;
            }
            for(V i:r.seeds)relax<Track>(top,a[i],U(p.shift)+src[i]);
            if constexpr(Track){costs.seeds+=r.seeds.size();costs.inits+=r.boundary.size();}
        }else{
            for(V i=0;i<a.size();++i)relax<Track>(top,a[i],U(p.shift)+src[i]);
            if constexpr(Track)costs.seeds+=a.size();
        }
        while(!queue.empty()){
            pop_heap(queue.begin(),queue.end(),greater<Hit>());
            auto [d,u]=queue.back();queue.pop_back();
            if(d>top.upper())break;
            if(label[u]!=d)continue;
            if constexpr(Track)++costs.settled;
            auto here=net.start[u],end=net.start[u+1];
            for(V j=here.arrivals;j<end.arrivals;++j){
                auto a=net.arrivals[j];if(a.cell==home)continue;
                auto& c=index.tier[0].cell[a.cell];
                if constexpr(Track){++costs.contacts;costs.live+=c.n;}
                for(V k=1;k<=c.n;++k){
                    auto& z=c.item(k);
                    if(U(d)+z.shift>top.upper())continue;
                    if constexpr(Track)++costs.offers;
                    top.offer(U(d)+z.shift+z.vec[a.pos],z.id);
                }
            }
            if(d>=top.upper())continue; // every actual arc is strictly positive
            if constexpr(Track)++costs.expanded;
            for(V j=here.arcs;j<end.arcs;++j){
                auto e=net.arcs[j];relax<Track>(top,e.v,U(d)+e.w);
            }
        }
        for(V v:touched)label[v]=INF;
    }
    template<bool Track>Answer finish(PackedTier& index,V q,V k,Method method,const Answer& prefix){
        if constexpr(Track){++costs.misses;costs.known+=prefix.size();}
        if(method==Method::scan)return index.complete<Track>(q,k);
        if constexpr(Track)++index.log.far;
        Top heap(index,k);
        for(auto [d,id]:prefix)heap.offer(d,id);
        auto& p=index.address[q];auto& h=index.tier[0].cell[p.cell[0]];
        auto& m=*index.maps.maps[0];
        auto src=m.arm.empty()?nullptr:m.arm.data()+p.arm[0];
        for(V i=1;i<=h.n;++i){
            auto& z=h.item(i);heap.offer(index.inside(0,q,src,z),z.id);
        }
        if(method==Method::inverse)inverse<Track>(index,q,heap);
        else propagate<Track>(index,q,heap,method==Method::rim);
        return heap.finish();
    }
};

// One near level. A walk or a rim build omits FarMap construction entirely.
// 'compare' is for a paired reader benchmark on the same geometry only.
struct Store:LiftMaps{
    unique_ptr<Network> network;
    unique_ptr<Surface> surface;
    double common_s=0,far_s=0,net_s=0,ring_s=0;
#ifdef LAB_ROW_BUDGETS
    // Optional, single-level construction. Keep only the CSR escape path.
    Store(const Core& c,unique_ptr<PortalMap> geometry,V nominal,const vector<V>& caps,
          V threads,relay::Policy rule)
      :LiftMaps(ArchiveLoad{}){
        double start=now();
        auto& m=maps.emplace_back(move(geometry));
        raw=m->arm.size();lift.resize(1);
        far=make_unique<FarMap>(ArchiveLoad{});
        auto& f=rows.emplace_back(make_unique<Factor>(*m,nominal,threads,false,false,rule,&caps));
        bounds.apply(*f,c.g);refs.push_back(f.get());original=f->words;
        common_s=now()-start;
        double t=now();network=make_unique<Network>(*m);net_s=now()-t;
        for(auto& cell:m->cells)vector<D>().swap(cell.metric);
        Graph().swap(m->overlay);vector<vector<PortalMap::Incidence>>().swap(m->rev);
    }
#endif
    Store(const Core& c,const Hierarchy& h,V width,V cap,Method method=Method::rim,
          bool compare=false,V threads=1,relay::Policy rule=relay::Policy::ball)
      :LiftMaps(ArchiveLoad{}){
        double start=now();
        auto& m=maps.emplace_back(make_unique<PortalMap>(h,c.g,width));
        raw=m->arm.size();lift.resize(1);
        double t=now();
        if(compare||method==Method::scan||method==Method::inverse)far=make_unique<FarMap>(h,*m);
        else far=make_unique<FarMap>(ArchiveLoad{});
        far_s=now()-t;
        auto& f=rows.emplace_back(make_unique<Factor>(*m,cap,threads,false,false,rule));
        bounds.apply(*f,c.g);refs.push_back(f.get());original=f->words;
        common_s=now()-start-far_s;
        if(compare||method==Method::walk||method==Method::rim){
            t=now();network=make_unique<Network>(*m);net_s=now()-t;
            if(compare||method==Method::rim){
                t=now();surface=make_unique<Surface>(c,*f,threads);ring_s=now()-t;
            }
        }
        for(auto& c:m->cells)vector<D>().swap(c.metric);
        Graph().swap(m->overlay);vector<vector<PortalMap::Incidence>>().swap(m->rev);
    }
};
static_assert(sizeof(PackedTier::Address)==64);
struct Reader:PackedTier{
    Method method;
    Workspace work;
    Reader(const Core& c,const FastMap& g,const Store& s,const vector<V>& initial,Method m)
      :PackedTier(c,g,initial,1,1),method(m),
       work(m==Method::rim||m==Method::walk?s.network.get():nullptr,m==Method::rim?s.surface.get():nullptr){
        if(&maps!=&s)throw logic_error("wrong store");
        if((m==Method::scan||m==Method::inverse)&&maps.far->out.empty())throw logic_error("missing hub labels");
        if((m==Method::rim||m==Method::walk)&&!work.graph)throw logic_error("missing overlay");
        if(m==Method::rim&&!work.jump)throw logic_error("missing interior separator");
        save_partial=m==Method::rim;
    }
    template<bool Track=false>Answer ask(V q,V k){
        if(!q||q>=address.size()||!k)throw invalid_argument("bad frontier query");
        if(!posts)return {};
        Answer out;
        if(k<=64){
            bool ok=k<=32?query_level<32,Track,16>(0,q,k,out):query_level<64,Track,16>(0,q,k,out);
            if(ok)return out;
            if constexpr(Track)++log.wide;
        }
        auto use=k>64&&method==Method::rim?Method::walk:method;
        return work.finish<Track>(*this,q,k,use,out);
    }
    size_t bytes()const{
        auto z=PackedTier::bytes()+sizeof(Reader)-sizeof(PackedTier)-sizeof(work)+work.bytes()+
               sizeof(Store)-sizeof(LiftMaps);
        if(work.graph){
            z-=maps.far->bytes()+meet.capacity()*sizeof(D);
            z+=sizeof(FarMap)+work.graph->bytes();
        }
        if(work.jump)z+=work.jump->bytes();
        return z;
    }
};
} // namespace lab::frontier
