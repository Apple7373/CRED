#pragma once
#include "factor.hpp"
#include "far.hpp"
namespace lab {
struct NearStats{
    uint64_t local=0,scanned=0,nonempty=0,objects=0,terms=0,fail=0,settled=0,read=0;
};
struct PortalIndex{
    const Core& c;
    const PortalMap& m;
    const Transfer& t;
    const Factor* symbols;
    const FarMap* far;
    int fallback;
    V budget;
    struct Item{V id,x,prev,next,pos;D offset;const D* arm;};
    vector<V> owner,head;
    vector<Item> members;
    V spare=0;
    size_t live=0;
    vector<uint64_t> heap;
    vector<D> dist;
    vector<V> touched;
    vector<Hit> queue;
    vector<D> query_cache;
    struct Cache{V id=0;vector<D> values;};
    vector<Cache> caches;
    explicit PortalIndex(const Core& core,const Transfer& rows,const vector<V>& objects,V limit=UINT32_MAX,
                         const FarMap* longer=nullptr,int route=0):
        c(core),m(rows.map),t(rows),symbols(rows.symbolic_bytes?&static_cast<const Factor&>(rows):nullptr),
        far(longer),fallback(route),budget(min(limit,rows.cap)),owner(c.id.size()),head(m.cells.size()),dist(m.overlay.size(),INF){
        if(far)check(far->plans.size()==head.size(),"wrong far directory");
        members.reserve(objects.size()+2);members.push_back({});
        if(symbols){caches.reserve(objects.size()+2);caches.emplace_back();}
        for(V v:objects)change('i',v);
    }
    void change(char op,V v){
        V z=owner[v];
        if(op=='i'){
            if(z)throw logic_error("duplicate vertex");
            auto x=c.id[v];auto& r=m.node[x];auto& first=head[r.cell];
            if(spare){z=spare;spare=members[z].next;}
            else {z=members.size();members.emplace_back();if(symbols)caches.emplace_back();}
            auto& s=members[z];
            s={v,x,0,first,0,c.offset[v],m.arm.empty()?nullptr:m.arm.data()+r.arm};
            if(first)members[first].prev=z;
            first=owner[v]=z;++live;
        }else if(op=='d'){
            if(!z)throw logic_error("inactive vertex");
            auto& s=members[z];
            if(s.prev)members[s.prev].next=s.next;
            else head[m.node[s.x].cell]=s.next;
            if(s.next)members[s.next].prev=s.prev;
            owner[v]=0;s.next=spare;spare=z;--live;
        }else throw invalid_argument("invalid update");
    }
    D tree(V u,V v)const{
        D both=c.offset[u]+c.offset[v];
        while(u!=v){if(c.offset[u]>c.offset[v])u=c.par[u];else v=c.par[v];}
        return both-2*c.offset[u];
    }
    template<bool Track=false> Answer ask(V q,V k,NearStats* stats=nullptr){
        if(symbols)return search<Track,true>(q,k,stats);
        return search<Track,false>(q,k,stats);
    }
    template<bool Track,bool Sparse> Answer search(V q,V k,NearStats* stats){
        if(!k)throw invalid_argument("positive k required");
        heap.clear();D top=INF;
        V x=c.id[q];auto& r=m.node[x];V b=r.cell;
        auto& home=m.cells[b];auto& row=t.rows[b];
        D shift=c.offset[q];
        const D* arm=m.arm.empty()?nullptr:m.arm.data()+r.arm;
        auto clip=[&](bool unique){
            if(heap.size()<k)return;
            nth_element(heap.begin(),heap.begin()+k-1,heap.end());
            heap.resize(k);top=D(heap.back()>>32);
            if(!unique)for(V j=0;j<k;j++)members[owner[V(heap[j])]].pos=j;
        };
        auto offer=[&](Item& s,uint64_t d,bool unique){
            if(d>top||d>=INF)return;
            auto key=(d<<32)|s.id;
            if(!unique){
                if(s.pos<heap.size()&&V(heap[s.pos])==s.id){
                    heap[s.pos]=min(heap[s.pos],key);return;
                }
                s.pos=heap.size();
            }
            heap.push_back(key);
            if(heap.size()>=2*size_t(k))clip(unique);
        };
        auto inner=[&](bool unique){
            for(V z=head[b];z;z=members[z].next){
                auto& s=members[z];
                if constexpr(Track)++stats->local;
                if(s.x==x)offer(s,tree(q,s.id),unique);
                else offer(s,uint64_t(shift)+m.same(x,s.x)+s.offset,unique);
            }
        };
        inner(true);
        if(!home.port.empty()){
            D root=shift+*min_element(arm,arm+home.port.size());
            V length=min<size_t>(budget,row.targets.size());
            D stop=length<row.targets.size()?min(row.targets[length].floor,row.stop):row.stop;
            if constexpr(Sparse)if(length)arm=symbols->expand_at(b,x,arm,query_cache);
            V begin=0;
            for(V j=0;j<length;j++){
                auto e=row.targets[j];
                if(uint64_t(root)+e.floor>top)break;
                if constexpr(Track)++stats->scanned;
                V z=head[e.cell];
                if constexpr(Track)stats->nonempty+=bool(z);
                for(;z;z=members[z].next){
                    auto& s=members[z];
                    if(uint64_t(root)+e.floor+s.offset>top)continue;
                    if constexpr(Track)++stats->objects;
                    if constexpr(Sparse){
                        auto& saved=caches[z];
                        if(saved.id!=s.id){
                            saved.id=s.id;
                            s.arm=symbols->expand_at(e.cell,s.x,m.arm.data()+m.node[s.x].arm,saved.values);
                        }else if(!symbols->book[e.cell].ends.empty())s.arm=saved.values.data();
                    }
                    uint64_t best=INF;
                    for(V p=begin;p<e.end;p++){
                        auto u=row.pairs[p];if constexpr(Track)++stats->terms;
                        best=min(best,uint64_t(u.d)+arm[u.a]+s.arm[u.b]);
                    }
                    auto score=best+shift+s.offset;
                    if(!t.guarded||score<uint64_t(root)+stop)offer(s,score,true);
                }
                begin=e.end;
            }
            // Only a strict gap can certify the omitted pairs: ids at an
            // equal distance can change which objects enter the answer.
            if(stop!=INF && uint64_t(root)+stop<=top){
                if(heap.size()>=k)clip(true);
                if(uint64_t(root)+stop<=top){
                    if constexpr(Track)++stats->fail;
                    // Keep the feasible bound. Both fallbacks are exact.
                    heap.clear();inner(false);
                    if(far){
                        bool direct=fallback==1||(!fallback && live*5<head.size());
                        far->template search<Track>(*this,b,shift,arm,root,top,offer,stats,direct);
                    }else{
                    queue.clear();
                    auto push=[&](V a,uint64_t d){
                        if(d>top || d>=dist[a])return;
                        if(dist[a]==INF)touched.push_back(a);
                        dist[a]=D(d);queue.emplace_back(D(d),a);
                        push_heap(queue.begin(),queue.end(),greater<Hit>());
                    };
                    for(V i=0;i<home.port.size();i++)push(home.port[i],uint64_t(shift)+arm[i]);
                    while(!queue.empty()){
                        pop_heap(queue.begin(),queue.end(),greater<Hit>());
                        auto [d,p]=queue.back();queue.pop_back();
                        if(d>top)break;
                        if(d!=dist[p])continue;
                        if constexpr(Track)++stats->settled;
                        for(auto [dst,j]:m.rev[p])if(dst!=b){
                            for(V z=head[dst];z;z=members[z].next){
                                auto& s=members[z];if constexpr(Track)++stats->read;
                                offer(s,uint64_t(d)+s.arm[j]+s.offset,false);
                            }
                        }
                        for(auto e:m.overlay[p])push(e.v,uint64_t(d)+e.w);
                    }
                    for(V p:touched)dist[p]=INF;
                    touched.clear();
                    }
                }
            }
        }
        if(heap.size()>k){nth_element(heap.begin(),heap.begin()+k,heap.end());heap.resize(k);}
        sort(heap.begin(),heap.end());Answer out;out.reserve(heap.size());
        for(auto v:heap)out.emplace_back(D(v>>32),V(v));return out;
    }
    size_t bytes()const{
        size_t extra=query_cache.capacity()*4+caches.capacity()*sizeof(Cache);
        for(auto& item:caches)extra+=item.values.capacity()*4;
        return sizeof(*this)+m.bytes()+t.bytes()+members.capacity()*sizeof(Item)+extra+(far?far->bytes():0)+
            (owner.capacity()+head.capacity()+touched.capacity()+dist.capacity()+c.par.capacity()+c.root.capacity()+c.offset.capacity()+c.id.capacity())*4+
            heap.capacity()*sizeof(uint64_t)+queue.capacity()*sizeof(Hit);
    }
};
} // namespace lab
