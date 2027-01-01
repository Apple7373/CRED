#pragma once
#include "portal.hpp"
namespace lab {
// For cell C and target T, a pair (a,b) is unnecessary when a shortest
// a--b path has another member of C's or T's port set in its interior
// (including a shared endpoint used as a zero-length pair). The remaining
// pairs are a canonical exact description over the extended boundaries.
// A row need only contain the short pairs. The first omitted target gives
// a lower bound for EVERY omitted pair, including those of seen targets.
struct Transfer {
    struct Term {D d;uint16_t a,b;};
    struct Entry {V cell;D floor;V end;};
    struct Row {
        vector<Entry> targets;
        vector<Term> pairs;
        D stop=INF;
        uint64_t settled=0,survive=0,cartesian=0;
    };
    const PortalMap& map;
    vector<Row> rows;
    V cap;
    size_t targets=0,pairs=0,settled=0,survive=0,cartesian=0;
    size_t raw=0,distinct=0,columns=0,patterns=0,words=0;
    size_t symbolic_bytes=0;
    bool guarded=false;size_t synthetic=0;
    struct Builder{
        struct Witness {V peak;D left;};
        struct Key{
            D d;V b,i;
            bool operator>(Key p)const{return d!=p.d?d>p.d:b!=p.b?b>p.b:i>p.i;}
        };
        const PortalMap& m;
        vector<V> pos,slot,touched;
        vector<vector<Term>> found;
        vector<vector<Witness>> peak;
        vector<Witness> trace;
        vector<Key> heap;
        vector<D> dist;
        explicit Builder(const PortalMap& pm):m(pm),pos(m.cells.size()),slot(m.overlay.size(),UINT32_MAX){}
        template<bool Trace=false>void construct(V src,Row& out,V count){
            auto& a=m.cells[src];V n=a.port.size();if(!n)return;
            dist.clear();heap.clear();
            if constexpr(Trace)trace.clear();
            auto relax=[&](V b,V i,D d,Witness w){
                if(d>=INF)return;
                if(slot[b]==UINT32_MAX){
                    slot[b]=PortalMap::limit(dist.size());
                    dist.resize(dist.size()+n,INF);touched.push_back(b);
                    if constexpr(Trace)trace.resize(dist.size());
                }
                D& x=dist[slot[b]+i];
                if constexpr(Trace){
                    if(w.peak<b)w={b,d};
                    auto& old=trace[slot[b]+i];
                    if(d<x||(d==x&&w.peak>old.peak))old=w;
                }
                if(d>=x)return;
                x=d;heap.push_back({d,b,i});push_heap(heap.begin(),heap.end(),greater<Key>());
            };
            for(V i=0;i<n;i++)relax(a.port[i],i,0,{a.port[i],0});
            bool full=false;
            while(!heap.empty()&&!full){
                pop_heap(heap.begin(),heap.end(),greater<Key>());
                auto [d,b,i]=heap.back();heap.pop_back();
                auto q=dist.data()+slot[b];if(q[i]!=d)continue;
                ++out.settled;
                // A shorter label at b can represent all continuations of
                // a dominated label, including through different target sets.
                bool redundant=false;
                for(V j=0;j<n;j++)if(j!=i && q[j]+a.d(i,j)<=d){redundant=true;break;}
                if(redundant)continue;
                ++out.survive;
                Witness w{};
                if constexpr(Trace)w=trace[slot[b]+i];
                for(auto [z,j]:m.rev[b]){
                    if(z==src)continue;
                    auto& t=m.cells[z];
                    if(!pos[z]){
                        if(out.targets.size()==count){out.stop=d;full=true;break;}
                        out.targets.push_back({z,d,0});
                        pos[z]=out.targets.size();
                        if(pos[z]>found.size())found.emplace_back();
                        found[pos[z]-1].clear();
                        if constexpr(Trace){
                            if(pos[z]>peak.size())peak.emplace_back();
                            peak[pos[z]-1].clear();
                        }
                        out.cartesian+=n*t.port.size();
                    }
                    auto& terms=found[pos[z]-1];bool drop=false;
                    for(auto p:terms)if(uint64_t(p.d)+a.d(i,p.a)+t.d(j,p.b)<=d){drop=true;break;}
                    if(!drop){
                        terms.push_back({d,uint16_t(i),uint16_t(j)});
                        if constexpr(Trace)peak[pos[z]-1].push_back(w);
                    }
                }
                if(!full)for(auto edge:m.overlay[b])relax(edge.v,i,d+edge.w,w);
            }
            size_t total=0;
            for(size_t j=0;j<out.targets.size();j++)total+=found[j].size();
            out.pairs.reserve(total);
            for(size_t j=0;j<out.targets.size();j++){
                auto& v=found[j];auto& rec=out.targets[j];pos[rec.cell]=0;
                if(v.empty()||v.front().d!=rec.floor)throw logic_error("invalid transfer envelope");
                out.pairs.insert(out.pairs.end(),v.begin(),v.end());rec.end=PortalMap::limit(out.pairs.size());
            }
            out.targets.shrink_to_fit();
            for(V v:touched)slot[v]=UINT32_MAX;
            touched.clear();
        }
    };
    struct Empty{};
    Transfer(const PortalMap& m,V top,Empty):map(m),rows(m.cells.size()),cap(top){}
    explicit Transfer(const PortalMap& m,V top,V workers=1):Transfer(m,top,Empty{}){
        atomic<V> idx=1;
        vector<thread> ts;
        vector<exception_ptr> failures(max<V>(workers,1));
        auto task=[&](V id){
            try{
                Builder w(m);
                while(true){
                    V first=idx.fetch_add(4);
                    if(first>=rows.size())break;
                    for(V i=first;i<rows.size()&&i<first+4;i++)w.construct(i,rows[i],top);
                }
            }catch(...){failures[id]=current_exception();idx=rows.size();}
        };
        for(V i=1;i<workers;i++)ts.emplace_back(task,i);
        task(0);for(auto& t:ts)t.join();
        for(auto e:failures)if(e)rethrow_exception(e);
        for(auto& r:rows){
            targets+=r.targets.size();pairs+=r.pairs.size();settled+=r.settled;
            survive+=r.survive;cartesian+=r.cartesian;
        }
        raw=distinct=pairs;words=m.arm.size();
    }
    size_t bytes()const{
        size_t v=sizeof(*this)+rows.capacity()*sizeof(Row)+symbolic_bytes;
        for(auto& r:rows)v+=r.targets.capacity()*sizeof(Entry)+r.pairs.capacity()*sizeof(Term);
        return v;
    }
};
} // namespace lab
