#pragma once
#include "transfer.hpp"
#include "capped.hpp"
#ifdef LAB_RELAY
#include "relay_driver.hpp"
#endif
#ifdef __GLIBC__
#include <malloc.h>
#endif
namespace lab {
// Share a real meeting vertex over all short irreducible portal pairs
// whose chosen shortest paths visit it. Its partial column is shared
// by both incoming and outgoing entries of a region. Taking a smaller
// minimum by combining different paths is safe: every combination is a
// walk, and we still retain every required equality.
struct Factor:Transfer{
    Factor(ArchiveLoad,const PortalMap& m,V limit):Transfer(m,limit,Empty{}) {}
    struct Resolved{ V pos;D base; };
    struct Collect{
        unordered_map<V,V> ids;
        vector<D> costs;
        vector<Resolved> result;
        uint16_t add(V h,V n,V j,D value){
            auto [it,added]=ids.try_emplace(h,ids.size());
            if(added)costs.resize(costs.size()+n,INF);
            auto r=it->second;
            if(r>UINT16_MAX)throw overflow_error("more than 65536 distinct meeting vertices per region");
            auto& x=costs[size_t(r)*n+j];
            if(x!=INF && x!=value)throw logic_error("not a shortest meeting path");
            x=value;return uint16_t(r);
        }
    };
    struct Plan{
        struct Atom{V port;D delta;};
        vector<Atom> atoms;
        vector<V> ends;
        void prepare(Collect& c,V n){
            vector<pair<V,V>> order(c.ids.begin(),c.ids.end());
            sort(order.begin(),order.end());c.result.resize(order.size());
            unordered_map<V,V>().swap(c.ids);
            std::map<vector<D>,V> intern;
            for(auto [h,j]:order){
                auto start=c.costs.begin()+size_t(j)*n;
                vector<D> z(start,start+n);
                D base=*min_element(z.begin(),z.end());
                if(base==INF)throw logic_error("empty meeting column");
                V idx=0,cnt=0;
                for(V i=0;i<n;i++)if(z[i]!=INF){idx=i;++cnt;z[i]-=base;}
                if(cnt>1){
                    auto [it,added]=intern.try_emplace(z,n+ends.size());
                    if(added){
                        for(V i=0;i<n;i++)if(z[i]!=INF)atoms.push_back({i,z[i]});
                        ends.push_back(PortalMap::limit(atoms.size()));
                    }
                    idx=it->second;
                }
                if(idx>UINT16_MAX)throw overflow_error("too many direction profiles");
                c.result[j]={idx,base};
            }
            vector<D>().swap(c.costs);atoms.shrink_to_fit();ends.shrink_to_fit();
        }
        void extend(const D* origin,D* dst)const{
            V first=0;
            for(V last:ends){
                D d=INF;
                for(V i=first;i<last;i++)d=min(d,origin[atoms[i].port]+atoms[i].delta);
                if(d==INF)throw overflow_error("direction value overflow");
                *dst++=d;first=last;
            }
        }
    };
    vector<Plan> book;
    // Record just the winning input atom for each composite column.
    // Equal vectors of choices share one straight-line evaluation plan
    // even when the actual scores at these vertices are all different.
    struct Programs {
        vector<V> offset;
        vector<vector<Plan::Atom>> code;
        static constexpr V lanes=8;
        vector<vector<uint16_t>> slot;
        size_t count=0,ops=0,executed=0,all=0,limited=0,ids=0;
        size_t bytes()const{return sizeof(*this)+offset.capacity()*sizeof(V)+code.capacity()*sizeof(code[0])+ops*sizeof(Plan::Atom)
             +slot.capacity()*sizeof(slot[0])+ids*sizeof(uint16_t);}
    };
    unique_ptr<Programs> runs;
    void compile(V workers=1,bool split=false){
        check(symbolic_bytes&&!runs&&workers>=1&&workers<=64,"expected uncompiled symbolic factor");
        runs=make_unique<Programs>();
        auto& s=*runs;
        s.offset.assign(map.node.size(),UINT32_MAX);
        s.code.resize(book.size());
        if(split)s.slot.resize(book.size());
        vector<V> head(book.size()),next(map.node.size());
        for(size_t x=map.node.size()-1;x>0;x--){
            auto& r=map.node[x];next[x]=head[r.cell];head[r.cell]=V(x);
        }
        atomic<V> row=1;
        vector<thread> pool;
        vector<exception_ptr> err(workers);
        auto build=[&](V id){
            try{
                vector<V> key;
                while(true){
                    V b=row.fetch_add(1);
                    if(b>=book.size())break;
                    const auto& p=book[b];auto& ops=s.code[b];
                    V n=p.ends.size();if(!n)continue;
                    key.resize(n);
                    constexpr V lanes=Programs::lanes;
                    const V blocks=(n+lanes-1)/lanes;
                    vector<std::map<array<V,lanes>,uint16_t>> partial;
                    if(split)partial.resize(blocks);
                    std::map<vector<V>,V> known;
                    for(V x=head[b];x;x=next[x]){
                        auto src=map.arm.data()+map.node[x].arm;
                        V start=0;
                        for(V j=0;j<n;j++){
                            V win=start;D best=INF;
                            for(V r=start;r<p.ends[j];r++){
                                auto t=p.atoms[r];D d=src[t.port]+t.delta;
                                if(d<best){best=d;win=r;}
                            }
                            if(best>=INF)throw logic_error("missing finite winning arm");
                            key[j]=win;start=p.ends[j];
                        }
                        if(split){
                            auto& ids=s.slot[b];s.offset[x]=PortalMap::limit(ids.size());
                            bool reject=false;
                            for(V j=0;j<blocks;j++){
                                if(ops.size()/lanes>=UINT16_MAX){reject=true;break;}
                                array<V,lanes> v{};
                                for(V t=0;t<lanes&&lanes*j+t<n;t++)v[t]=key[lanes*j+t];
                                auto [it,fresh]=partial[j].try_emplace(v,uint16_t(ops.size()/lanes));
                                if(fresh)for(V z:v)ops.push_back(p.atoms[z]);
                                ids.push_back(it->second);
                            }
                            if(reject||ops.size()>max<size_t>(lanes*blocks,size_t(n)*map.cells[b].size/4)){
                                for(V u=head[b];u;u=next[u])s.offset[u]=UINT32_MAX;
                                ops.clear();ids.clear();break;
                            }
                            continue;
                        }
                        auto [it,fresh]=known.try_emplace(key,PortalMap::limit(ops.size()));
                        if(fresh){
                            // At most one quarter of the number of dense
                            // slots, plus one program for very small cells.
                            if(known.size()>max<size_t>(1,map.cells[b].size/4)){
                                for(V u=head[b];u;u=next[u])s.offset[u]=UINT32_MAX;
                                ops.clear();break;
                            }
                            for(V r:key)ops.push_back(p.atoms[r]);
                        }
                        s.offset[x]=it->second;
                    }
                    ops.shrink_to_fit();
                    if(split)s.slot[b].shrink_to_fit();
                }
            }catch(...){err[id]=current_exception();row=book.size();}
        };
        for(V j=1;j<workers;j++)pool.emplace_back(build,j);
        build(0);for(auto& x:pool)x.join();
        for(auto& e:err)if(e)rethrow_exception(e);
        for(V b=1;b<book.size();b++){
            auto& p=book[b];size_t n=p.ends.size();if(!n)continue;
            s.ops+=s.code[b].capacity();s.count+=s.code[b].size()/(split?Programs::lanes:n);
            if(split)s.ids+=s.slot[b].capacity();
            s.all+=n*map.cells[b].size;
            if(s.code[b].empty())++s.limited;else s.executed+=n*map.cells[b].size;
        }
        symbolic_bytes+=s.bytes()+sizeof(runs);
    }
    const D* expand(V b,const D* src,vector<D>& tmp)const{
        size_t k=map.cells[b].port.size();
        auto& p=book[b];
        if(p.ends.empty())return src;
        tmp.resize(k+p.ends.size());
        copy_n(src,k,tmp.data());p.extend(src,tmp.data()+k);
        return tmp.data();
    }
    const D* expand_at(V b,V x,const D* src,vector<D>& tmp)const{
        if(!runs||runs->offset[x]==UINT32_MAX)return expand(b,src,tmp);
        size_t k=map.cells[b].port.size(),n=book[b].ends.size();
        if(!runs->slot.empty()){
            constexpr V lanes=Programs::lanes;
            const V blocks=(n+lanes-1)/lanes;
            auto ids=runs->slot[b].data()+runs->offset[x];
            auto code=runs->code[b].data();
            tmp.resize(k+blocks*lanes);copy_n(src,k,tmp.data());
            D* out=tmp.data()+k;
            for(V j=0;j<blocks;j++){
                auto p=code+lanes*ids[j];
                for(V t=0;t<lanes;t++)*out++=src[p[t].port]+p[t].delta;
            }
            return tmp.data();
        }
        auto p=runs->code[b].data()+runs->offset[x];
        tmp.resize(k+n);copy_n(src,k,tmp.data());
        for(size_t j=0;j<n;j++)tmp[k+j]=src[p[j].port]+p[j].delta;
        return tmp.data();
    }
    // Requires exclusive access to the map until construction finishes.
    // Its member arm rows will be expanded in place; the prefix is unchanged.
#ifdef LAB_RELAY
    explicit Factor(PortalMap& m,V top,V workers=1,bool symbolic=false,bool capped=false,
                    relay::Policy policy=relay::Policy::heap
#ifdef LAB_ROW_BUDGETS
                    ,const vector<V>* budgets=nullptr
#endif
                    ):Transfer(m,top,Empty{}){
#ifdef LAB_ROW_BUDGETS
        if(budgets)check(budgets->size()==rows.size(),"row budget count");
#endif
        relay::Context context(m,policy);
#else
    explicit Factor(PortalMap& m,V top,V workers=1,bool symbolic=false,bool capped=false):Transfer(m,top,Empty{}){
#endif
        const size_t n=rows.size();
        guarded=capped;
        atomic<uint64_t> next_token=m.overlay.size();
        vector<Collect> dict(n);
        vector<mutex> locks(n);
        atomic<V> idx=1;
        vector<thread> ts;
        vector<exception_ptr> fail(max<V>(1,workers));
        vector<size_t> rawcounts(fail.size());
        auto task=[&](V tid){
            try{
#ifdef LAB_RELAY
                relay::Executor b(m,context);
#else
                Builder b(m);
#endif
                while(true){
                    V x=idx.fetch_add(1);
                    if(x>=n)break;
                    Row temp;
#if defined(LAB_RELAY) && defined(LAB_ROW_BUDGETS)
                    b.construct<true>(x,temp,budgets?(*budgets)[x]:top);
#else
                    b.construct<true>(x,temp,top);
#endif
                    auto& row=rows[x];row.stop=temp.stop;row.cartesian=temp.cartesian;
                    row.settled=temp.settled;row.survive=temp.survive;
                    row.targets=move(temp.targets);
                    if(capped)while(!row.targets.empty()&&row.targets.back().floor>=row.stop)row.targets.pop_back();
                    rawcounts[tid]+=temp.pairs.size();
                    row.pairs.reserve(row.targets.size()*3);
                    for(size_t e=0;e<row.targets.size();e++){
                        auto& dst=row.targets[e];V y=dst.cell;
                        if(capped)Capped::combine(m.cells[x],m.cells[y],row.stop,b.found[e],b.peak[e],next_token);
                        size_t start=row.pairs.size();
                        scoped_lock lock(locks[x],locks[y]);
                        for(size_t j=0;j<b.found[e].size();j++){
                            auto p=b.found[e][j];auto w=b.peak[e][j];
                            auto i1=dict[x].add(w.peak,m.cells[x].port.size(),p.a,w.left);
                            auto i2=dict[y].add(w.peak,m.cells[y].port.size(),p.b,p.d-w.left);
                            bool seen=false;
                            for(size_t r=start;r<row.pairs.size();r++)if(row.pairs[r].a==i1){
                                if(row.pairs[r].b!=i2)throw logic_error("ambiguous meeting vertex");
                                seen=true;break;
                            }
                            if(!seen)row.pairs.push_back({0,i1,i2});
                        }
                        dst.end=PortalMap::limit(row.pairs.size());
                    }
                    row.pairs.shrink_to_fit();
                }
            }catch(...){fail[tid]=current_exception();idx=n;}
        };
        for(V i=1;i<workers;i++)ts.emplace_back(task,i);
        task(0);for(auto& t:ts)t.join();
        for(auto p:fail)if(p)rethrow_exception(p);
#ifdef LAB_RELAY
        context.network.reset();
#endif
        for(auto k:rawcounts)raw+=k;
        synthetic=next_token.load()-m.overlay.size();
        vector<mutex>().swap(locks);
        vector<Plan> plan(n);
        for(V i=1;i<n;i++){
            columns+=dict[i].ids.size();
            auto& c=m.cells[i];
            plan[i].prepare(dict[i],c.port.size());
            patterns+=plan[i].ends.size();
            words+=c.size*(c.port.size()+plan[i].ends.size());
        }
        // Fold scalar offsets into the transfer, leaving compact column IDs.
        // Different witnesses can even fold to the same normalized pair.
        for(V x=1;x<n;x++){
            auto& r=rows[x];targets+=r.targets.size();distinct+=r.pairs.size();
            settled+=r.settled;survive+=r.survive;cartesian+=r.cartesian;
            V start=0,out=0;
            for(auto& dst:r.targets){
                V first=out;D lower=INF;
                for(V j=start;j<dst.end;j++){
                    auto p=r.pairs[j];
                    auto u=dict[x].result[p.a],v=dict[dst.cell].result[p.b];
                    p={u.base+v.base,uint16_t(u.pos),uint16_t(v.pos)};
                    lower=min(lower,p.d);
                    bool seen=false;
                    for(V i=first;i<out;i++)if(p.a==r.pairs[i].a&&p.b==r.pairs[i].b){
                        r.pairs[i].d=min(r.pairs[i].d,p.d);seen=true;break;
                    }
                    if(!seen)r.pairs[out++]=p;
                }
                if(lower!=dst.floor)throw logic_error("bad meeting-vertex bound");
                start=dst.end;dst.end=out;
            }
            r.pairs.resize(out);r.pairs.shrink_to_fit();pairs+=out;
        }
        vector<Collect>().swap(dict);
#ifdef __GLIBC__
        // On continent-sized instances, return now-unused allocator
        // pages before growing the dense directional table.
        if(env_int("TRIM",0))malloc_trim(0);
#endif
        if(symbolic){
            book=move(plan);symbolic_bytes=sizeof(book)+book.capacity()*sizeof(Plan);
            for(auto& p:book)symbolic_bytes+=p.atoms.capacity()*sizeof(Plan::Atom)+p.ends.capacity()*4;
            return;
        }
        PortalMap::limit(words);
        if(words>env_double("MAX_WORDS",1400000000.))throw runtime_error("direction allocation limit "+to_string(words));
        vector<D> expanded(words);size_t pos=0;
        for(V x=1;x<m.node.size();x++){
            auto& r=m.node[x];V z=r.cell;V len=m.cells[z].port.size();
            if(len){
                auto src=m.arm.data()+r.arm;auto dst=expanded.data()+pos;
                copy_n(src,len,dst);plan[z].extend(src,dst+len);
            }
            r.arm=PortalMap::limit(pos);pos+=len+plan[z].ends.size();
        }
        if(pos!=words)throw logic_error("wrong direction count");
        m.arm.swap(expanded);
    }
};
} // namespace lab
