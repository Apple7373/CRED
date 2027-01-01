#pragma once
#include "monotone_pack.hpp"
#include "rank_rows.hpp"
// Shared physical hub columns. Each cross-region certificate supplies the
// *identities* of hubs, never prices, answers or active sets. This compiler
// obtains their costs from the elimination geometry, including same-region
// detours, and independently constructs the rank envelope.
namespace lab::waypoint {
using U=uint64_t;
using List=vector<V>;
using Map=obligations::Map;
using Mode=residence::Mode;
struct Selection{
    V b,d;
    List hubs;             // original vertices in increasing numerical order
};
inline vector<Selection> load(const string& path,V n,V cells,V goal){
    ifstream f(path,ios::binary);check(bool(f),"physical solution missing");
    auto get=[&](){V z;f.read((char*)&z,4);if(!f)throw runtime_error("physical solution truncated");return z;};
    check(get()==0x47454f31&&get()==n&&get()==cells&&get()==goal,"incompatible geodesic selection");
    V count=get();U cost=get(),lower=get();
    vector<Selection> all;all.reserve(count);
    while(count--){
        V b=get(),d=get(),needed=get(),meta=get(),a=meta&255,p=meta>>8&255,s=meta>>16;
        check(b&&d&&b!=d&&b<=cells&&d<=cells&&needed>=a&&a&&p<=a&&cost>=a&&lower>=p,"bad physical block");
        cost-=a;lower-=p;auto& z=all.emplace_back(Selection{b,d});
        for(V i=0;i<a;i++){V x=get();check(x&&x<=n&&(!i||z.hubs.back()<x),"unsorted vertices");z.hubs.push_back(x);}
        f.ignore(4*U(p+s));check(bool(f),"short physical witness trailer");
    }
    check(!cost&&!lower&&f.peek()==EOF,"trailing or inconsistent physical selection");
    return all;
}
struct Record{
    V b,d;
    List hub;
    D floor=INF;
};
struct Site{
    List contacts,hubs,forward,incident;
    vector<vector<D>> col;  // one vector per *contact*
    V position(V h)const{
        auto i=lower_bound(hubs.begin(),hubs.end(),h);
        if(i==hubs.end()||*i!=h)throw logic_error("unregistered vertex");
        return V(i-hubs.begin());
    }
};
struct Point{V local=0;D mu=0,gate=INF;};
struct Atlas{
    V H;
    vector<Site> sites;
    vector<Record> arcs;
    vector<Point> points;
    vector<D> distance;
    struct Stats{
        U contacts=0,targets=0,terms=0,priced=0,same=0,far=0,vertices=0,labels=0,columns=0,positions=0;
        V widest=0,depth=0;
        double prepare_s=0,rank_s=0,local_s=0,prices_s=0,order_s=0,seconds=0;
    } stat;
    Atlas(const Core& core,const Map& raw,V coverage,const vector<Selection>& selection):H(coverage){
        auto t0=now();auto& m=*raw.maps.at(0);auto& far=*raw.far;
        sites.resize(m.cells.size());points.resize(m.node.size());
        check(coverage&&core.orig.size()==m.node.size(),"invalid geometry");
        for(V x=1;x<m.node.size();++x){
            auto z=m.node[x];auto& a=sites[z.cell];V width=m.cells[z.cell].port.size();
            if(width)points[x].mu=*min_element(m.arm.data()+z.arm,m.arm.data()+z.arm+width);
            for(auto e:core.g[x])if(m.node[e.v].cell!=z.cell){
                a.contacts.push_back(x);++stat.contacts;break;
            }
        }
        pair<V,V> last{};
        arcs.reserve(selection.size());
        for(auto& s:selection){
            V b=s.b,d=s.d;
            check(b&&d&&b!=d&&b<sites.size()&&d<sites.size()&&pair{b,d}>last&&!s.hubs.empty(),"duplicate or unsorted region pair");
            last={b,d};V id=arcs.size();
            sites[b].forward.push_back(id);sites[b].incident.push_back(id);sites[d].incident.push_back(id);
            auto& block=arcs.emplace_back(Record{b,d});
            for(V v:s.hubs){
                auto x=core.id.at(v);check(core.orig.at(x)==v&&v&&(block.hub.empty()||block.hub.back()<x),"hub is not a core vertex");
                block.hub.push_back(x);sites[b].hubs.push_back(x);sites[d].hubs.push_back(x);
            }
            ++stat.targets;stat.terms+=block.hub.size();stat.widest=max(stat.widest,V(block.hub.size()));
        }
        List used;
        for(V b=1;b<sites.size();++b){
            auto& w=sites[b];auto& h=w.hubs;
            sort(h.begin(),h.end());h.erase(unique(h.begin(),h.end()),h.end());
            check(h.empty()||!w.contacts.empty(),"hub in isolated cell");
            used.insert(used.end(),h.begin(),h.end());
            stat.columns+=h.size();stat.depth=max(stat.depth,V(h.size()));
            stat.positions+=U(h.size())*m.cells[b].size;
        }
        sort(used.begin(),used.end());used.erase(unique(used.begin(),used.end()),used.end());
        stat.vertices=used.size();
        stat.prepare_s=now()-t0;
        obligations::Rank radius(core,m,H);
        auto t1=now();stat.rank_s=t1-t0-stat.prepare_s;
        U local=0;
        for(V x=1;x<m.node.size();++x)local+=sites[m.node[x].cell].contacts.size();
        distance.reserve(PortalMap::limit(local));
        for(V x=1;x<m.node.size();++x){
            auto& a=points[x];a.local=PortalMap::limit(distance.size());
            for(V i:sites[m.node[x].cell].contacts){
                D d=m.same(x,i);distance.push_back(d);
                a.gate=min<U>(a.gate,U(d)+radius.threshold[i]+1);
            }
        }
        auto t2=now();stat.local_s=t2-t1;
        // Materialize upward prices only for vertices named by the proof.
        using Pair=pair<V,D>;
        vector<vector<Pair>> bucket(used.size());
        List pos(m.node.size(),UINT32_MAX);
        auto expand=[&](V v,auto take){
            auto z=m.node[v];auto p=m.arm.data()+z.arm;auto& plan=far.plans[z.cell];
            for(auto e:far.out[z.cell]){
                U value=U(plan.apply(e.idx,p))+e.base;
                if(value<INF)take(e.other,D(value));
            }
        };
        for(V j=0;j<used.size();++j){
            V v=used[j];pos[v]=j;
            expand(v,[&](V h,D d){bucket[j].emplace_back(h,d);++stat.labels;});
        }
        vector<D> marked(far.in.size(),INF);List touched;
        for(V b=1;b<sites.size();++b){
            auto& site=sites[b];
            for(auto x:site.contacts){
                auto& z=site.col.emplace_back();z.reserve(site.hubs.size());
                expand(x,[&](V a,D value){marked[a]=value;touched.push_back(a);});
                for(V h:site.hubs){
                    D score=INF;
                    if(m.node[h].cell==b){score=m.same(x,h);++stat.same;}
                    else{
                        for(auto [k,c]:bucket[pos[h]])score=min(score,D(marked[k]+c));
                        ++stat.far;
                    }
                    if(score==INF)throw logic_error("unreachable physical column");
                    z.push_back(score);++stat.priced;
                }
                for(V h:touched)marked[h]=INF;touched.clear();
            }
        }
        auto t3=now();stat.prices_s=t3-t2;
        // The best possible region-wide floor for this fixed source
        // offset mu and this gate. Every minimizing required pair itself
        // realizes equality. Ignore sums not needed by that contact.
        for(auto& a:arcs){
            auto& x=sites[a.b];auto& y=sites[a.d];
            for(V h:a.hub){
                V l=x.position(h),r=y.position(h);
                D right=INF;for(auto& p:y.col)right=min(right,p[r]);
                for(V j=0;j<x.contacts.size();++j){
                    V i=x.contacts[j];U d=U(x.col[j][l])+right;
                    if(d>=INF||d>radius.threshold[i])continue;
                    if(d<points[i].mu)throw logic_error("negative physical floor");
                    a.floor=min(a.floor,D(d-points[i].mu));
                }
            }
            check(a.floor<INF,"empty height-restricted cell pair");
        }
        for(auto& s:sites)sort(s.forward.begin(),s.forward.end(),[&](V i,V j){
            return tie(arcs[i].floor,arcs[i].d)<tie(arcs[j].floor,arcs[j].d);
        });
        stat.order_s=now()-t3;stat.seconds=now()-t0;
    }
};
enum Layout:V{fold,literal,slices,nearby};
struct Table{
    struct Span{vector<vector<D>> column;}; // contact-major, then stored position
    struct Handle{V start=0,width=0,length=0;};
    struct Entry{
        U value;
        static constexpr V cap=(1u<<20)-1;
        Entry(V cell,V left,V right,V len,D bound){
            if(cell>UINT16_MAX||left>=2048||right>=2048||!len||len>63)throw overflow_error("packed slice descriptor");
            value=U(cell)|(U(left)<<16)|(U(right)<<27)|(U(len)<<38)|(U(min(cap,bound))<<44);
        }
        V cell()const{return value&65535;}
        V a()const{return value>>16&2047u;}
        V b()const{return value>>27&2047u;}
        V width()const{return value>>38&63u;}
        D floor()const{return value>>44;}
    };
    static_assert(sizeof(Entry)==8);
    struct Stats{
        U axes=0,values=0,words=0,endpoints=0,distinct=0,standalone=0,joined=0,dual=0,retained=0;
        U distinct_groups=0,maximal=0,edges=0,clipped=0,rightwide=0,pad=0,visited=0;
        V largest=0,maxpos=0;
        double new_s=0,code_s=0,expand_s=0,seconds=0;
    } stat;
    V mode;
    unique_ptr<Map> store;
    unique_ptr<FastMap> fast;
    unique_ptr<residence::Plan> plan;
    unique_ptr<flat_cursor::Program> classic;
    vector<flat_cursor::Program::Point> point;
    vector<Handle> handles;
    vector<Entry> entries;
    static V front(const PortalMap::Cell& z){return PortalMap::limit(z.port.size()+2ull*z.trace);}
    Table(const Graph& g,const Core& c,const Hierarchy& tree,V width,const Atlas& src,V kind):mode(kind){
        check(mode<=nearby,"unknown layout");
        auto begin=now();store=make_unique<Map>(tree,c.g,width);
        auto& m=*store->maps[0];auto& f=*store->rows[0];
        check(m.cells.size()==src.sites.size(),"unexpected atlas");
        store->frozen();lineage::expand(*store,lineage::Method::minimax);
        auto ready=now();stat.new_s=ready-begin;
        vector<Span> span(src.sites.size());
        vector<List> location(src.sites.size());
        vector<vector<D>> delta(src.sites.size());
        vector<array<V,2>> pointer(src.arcs.size());handles.resize(src.sites.size());
        U wordCount=m.arm.size();
        List ordinal;
        if(mode==nearby){
            ordinal.resize(src.arcs.size());
            for(auto& x:src.sites)for(V i=0;i<x.forward.size();++i)ordinal[x.forward[i]]=i;
        }
        for(V b=1;b<m.cells.size();++b){
            auto& s=src.sites[b];auto& out=span[b];auto& place=location[b];auto& price=delta[b];
            auto& z=m.cells[b];V prefix=front(z);V n=s.hubs.size(),h=s.contacts.size();
            place.resize(n);price.resize(n);out.column.resize(h);
            List axis; // offsets in the uncompressed atlas
            if(mode>=slices){
                vector<List> requests;requests.reserve(s.incident.size());
                auto placed=s.incident;
                if(mode==nearby){
                    // Give the most frequently visited prefix a chance to
                    // share the first cache lines of the physical row.
                    stable_sort(placed.begin(),placed.end(),[&](V p,V q){
                        return ordinal[p]*2+V(src.arcs[p].b!=b)<ordinal[q]*2+V(src.arcs[q].b!=b);
                    });
                }
                for(V id:placed)requests.push_back(src.arcs[id].hub);
                monotone::Packing opt(requests);
                for(V j=0;j<s.incident.size();++j){
                    V k=placed[j];
                    pointer[k][src.arcs[k].d==b]=prefix+opt.offset[j];
                }
                stat.endpoints+=opt.total;stat.distinct+=opt.distinct;stat.standalone+=opt.standalone;
                stat.retained+=opt.tape.size();stat.joined+=opt.joined;stat.dual+=opt.dual;
                stat.distinct_groups+=opt.unique;stat.maximal+=opt.maximal;stat.edges+=opt.edges;
                for(V x:opt.tape)axis.push_back(s.position(x));
            }else{
                map<vector<D>,V> code;
                for(V i=0;i<n;++i){
                    if(mode==literal){place[i]=prefix+axis.size();axis.push_back(i);continue;}
                    vector<D> a;for(auto& row:s.col)a.push_back(row[i]);
                    auto lo=*min_element(a.begin(),a.end());price[i]=lo;
                    for(auto& v:a)v-=lo;
                    auto [it,put]=code.try_emplace(move(a),axis.size());
                    if(put)axis.push_back(i);
                    place[i]=prefix+it->second;
                }
            }
            for(V j=0;j<h;++j){
                auto& row=out.column[j];row.reserve(axis.size());
                for(V i:axis)row.push_back(s.col[j][i]-price[i]);
            }
            V count=axis.size();
            handles[b].length=count;
            if(mode>=slices&&count)stat.pad+=3ull*z.size;
            wordCount+=U(z.size)*(count+(mode>=slices&&count?3:0));
            stat.axes+=count;stat.values+=U(z.size)*count;
            stat.largest=max(stat.largest,count);
        }
        // The local path code is already installed. Absolute slots include
        // that prefix. No adjustment to distance labels will follow.
        entries.reserve(mode>=slices?src.arcs.size():0);
        for(V b=1;b<m.cells.size();++b){
            auto& site=src.sites[b];auto& row=f.rows[b];
            handles[b].start=PortalMap::limit(entries.size());handles[b].width=site.forward.size();
            for(V id:site.forward){
                auto& item=src.arcs[id];V d=item.d;
                if(mode>=slices){
                    auto [p,q]=pointer[id];entries.emplace_back(d,p,q,item.hub.size(),item.floor);
                    stat.maxpos=max({stat.maxpos,p,q});stat.clipped+=item.floor>Entry::cap;
                }else{
                    for(V h:item.hub){
                        V j=site.position(h),k=src.sites[d].position(h);
                        V p=location[b][j],q=location[d][k];
                        D cost=delta[b][j]+delta[d][k];
                        if(max(p,q)>65535||cost>=INF)throw overflow_error("physical price/offset");
                        row.pairs.push_back({cost,uint16_t(p),uint16_t(q)});
                        stat.maxpos=max({stat.maxpos,p,q});stat.rightwide+=q>255;
                    }
                    row.targets.push_back({d,item.floor,PortalMap::limit(row.pairs.size())});
                }
            }
            f.targets+=row.targets.size();f.pairs+=row.pairs.size();
        }
        if(mode<slices)check(f.targets==src.stat.targets&&f.pairs==src.stat.terms,"physical arc count");
        else check(stat.endpoints==2*src.stat.terms&&entries.size()==src.stat.targets&&stat.retained+stat.dual==stat.standalone,
                   "invalid tape lengths");
        auto compiled=now();stat.code_s=compiled-ready;
        vector<D> joined(PortalMap::limit(wordCount),INF);V next=0;
        for(V x=1;x<m.node.size();++x){
            auto& at=m.node[x];V b=at.cell;auto& bucket=span[b];auto& p=src.points[x];
            V prefix=front(m.cells[b]),len=handles[b].length;
            auto old=m.arm.data()+at.arm-at.depth;V size=at.depth+prefix;
            copy_n(old,size,joined.data()+next);at.arm=next+at.depth;
            next+=size;
            if(!len)continue;
            auto* data=joined.data()+next;auto* access=src.distance.data()+p.local;
            for(V j=0;j<bucket.column.size();++j){
                D d=access[j];auto cur=bucket.column[j].data();
                for(V z=0;z<len;++z)data[z]=min(data[z],D(cur[z]+d));
            }
            ++stat.visited;next+=len+(mode>=slices?3:0);
        }
        check(next==wordCount,"unexpected tape allocation");m.arm.swap(joined);f.words=m.arm.size();stat.words=f.words;
        vector<D>().swap(joined);
        fast=make_unique<FastMap>(g,*store,0);plan=make_unique<residence::Plan>(*store);
        if(mode<slices){
            classic=make_unique<flat_cursor::Program>(*store);check(classic->valid,"flat cursor fields");
            vector<Handle>().swap(handles);
        }else point.resize(m.node.size());
        for(V x=1;x<m.node.size();++x){
            auto& a=src.points[x];(mode>=slices?point:classic->point)[x]={a.mu,a.gate};
        }
        stat.expand_s=now()-compiled;stat.seconds=now()-begin;
    }
    size_t extra()const{
        return sizeof(*this)+point.capacity()*sizeof(point[0])+entries.capacity()*sizeof(Entry)+handles.capacity()*sizeof(Handle);
    }
};
struct Classic:flat_cursor::Index{
    const Table& owner;
    Classic(const Core& c,const Table& p,const List& s)
        :flat_cursor::Index(c,*p.fast,*p.plan,*p.classic,s,flat_cursor::start),owner(p){}
    template<bool Track=false>Answer ask(V q,V k){return search<flat_cursor::start,Track>(q,k);}
    size_t bytes()const{return sizeof(*this)-sizeof(flat_cursor::Index)+flat_cursor::Index::bytes()+owner.extra();}
};
enum ReadMode:V{scalar,masked,overlap,scout,native,locality,early};
template<V M>inline D score(const D* a,const D* b,V width){
    static_assert(M<=early);
    if constexpr(M==scalar){
        D best=INF;
        for(V i=0;i<width;++i)best=min(best,D(a[i]+b[i]));
        return best;
    }
#ifdef __SSE4_1__
    auto load=[&](V i){
        auto x=_mm_loadu_si128(reinterpret_cast<const __m128i*>(a+i));
        auto y=_mm_loadu_si128(reinterpret_cast<const __m128i*>(b+i));
        return _mm_add_epi32(x,y);
    };
    alignas(64) static constexpr V masks[4][4]={
        {0,UINT32_MAX,UINT32_MAX,UINT32_MAX},{0,0,UINT32_MAX,UINT32_MAX},
        {0,0,0,UINT32_MAX},{0,0,0,0}
    };
    auto mask=[](V i){return _mm_load_si128(reinterpret_cast<const __m128i*>(masks[(i-1)&3]));};
    auto v=load(0);
    if constexpr(M==overlap){
        if(width<4)v=_mm_or_si128(v,mask(width));
        for(V j=4;j<width;j+=4)v=_mm_min_epu32(v,load(min(j,width-4)));
    }else{
        // Mask only the partial group, then take the minimum with earlier
        // complete groups. Discarding after the reduction would lose lanes.
        V j=(width-1)&~3u;
        v=_mm_or_si128(load(j),mask(width));
        for(V i=0;i<j;i+=4)v=_mm_min_epu32(v,load(i));
    }
    v=_mm_min_epu32(v,_mm_srli_si128(v,8));
    v=_mm_min_epu32(v,_mm_srli_si128(v,4));
    return min(INF,D(_mm_cvtsi128_si32(v)));
#else
    return score<scalar>(a,b,width);
#endif
}
template<V M>struct Reader:staging::Index{
    const Table& layout;
    struct Job{Item z;const D* left;uint16_t slot,n;};
    Reader(const Core& c,const Table& data,const vector<V>& ids)
        :staging::Index(c,*data.fast,*data.plan,ids,M==native?Mode::native:Mode::slab),layout(data){
        check(data.mode==(M<locality?slices:nearby),"not the expected packed tape");
        for(V x=1;x<address.size();++x){
            auto& a=address[x];auto& p=data.point[a.x];auto& z=data.handles[a.cell[0]];
            a.cell[1]=a.shift+p.offset;a.cell[2]=min(INF,a.shift+p.stop);
            a.cell[3]=z.start;a.arm[1]=z.width;a.arm[2]=z.length;
        }
    }
    size_t bytes()const{
        return sizeof(*this)-sizeof(staging::Index)+staging::Index::bytes()+layout.extra()+
              (M==native?layout.plan->bytes():0);
    }
    template<V N,bool Track,V B>bool eval(V q,V k,Answer& out){
        auto& x=address[q];auto& map=*maps.maps[0];
        V home=x.cell[0],end=x.arm[1];U start=x.cell[1],gate=x.cell[2];
        auto local=map.arm.data()+x.arm[0];
        auto links=end?layout.entries.data()+x.cell[3]:nullptr;
        for(V j=0;j<min(40u,end);j+=8)__builtin_prefetch(links+j,0,2);
        for(V j=0;j<min(80u,x.arm[2]);j+=16)__builtin_prefetch(local+j,0,2);
        __builtin_prefetch(local,0,2);
        if constexpr(M==early)for(V j=0;j<min(10u,end);++j){
            auto h=links[j];__builtin_prefetch(local+h.a(),0,2);__builtin_prefetch(&head[h.cell()],0,2);
        }
        using Key=KeyOrder<true>;
        alignas(64) U best[N];V count=0;D upper=D(gate);bool ready=false;
        auto reduce=[&](){
            fill(best+count,best+N,Key::invalid);Key::sort<N>(best);
            if(count>=k){count=k;upper=Key::length(best[k-1]);}
            ready=true;
        };
        auto put=[&](V id,U dist){
            if(dist>upper||dist>=gate)return;
            U key=Key::pack(dist,id);
            if(ready){
                if(key>=best[k-1])return;
                V u=k-1;while(u&&best[u-1]>key){best[u]=best[u-1];--u;}
                best[u]=key;upper=Key::length(best[k-1]);
            }else{
                best[count++]=key;if(count==N)reduce();
            }
        };
        auto& cell=tier[0].cell[home];
        if constexpr(Track){++log.reads;log.live+=cell.n;log.local+=cell.n;}
        for(V j=1;j<=cell.n;++j){
            auto& it=cell.item(j);put(it.id,inside(0,q,local,it));
        }
        alignas(64) Job jobs[B+2];V used=0;
        auto consume=[&](){
            if constexpr(Track){++stats.groups;stats.committed+=used;}
            for(V j=0;j<used;++j){
                auto it=jobs[j];auto z=it.z;
                auto raw=score<M>(it.left,z.vec+it.slot,it.n);
                if constexpr(Track){
                    ++log.visits;log.terms+=it.n;log.resident+=z.vec!=map.arm.data()+address[z.id].arm[0];
                }
                put(z.id,U(raw)+x.shift+z.shift);
            }
            used=0;
        };
        for(V i=0;i<end;++i){
            auto link=links[i];U lower=start+link.floor();
            if(lower>upper)break;
            if(i+6<end){
                auto y=links[i+6];__builtin_prefetch(&head[y.cell()],0,2);
                if constexpr(M>=scout)__builtin_prefetch(local+y.a(),0,2);
            }
            const auto& h=head[link.cell()];uint16_t n=uint16_t(link.width());
            if constexpr(Track){
                ++log.reads;log.live+=h.n;stats.empty+=!h.n;stats.overflow+=h.n>3;stats.candidates+=h.n;
            }
            auto offer=[&](V p,const Item& z){
                jobs[p]={z,local+link.a(),uint16_t(link.b()),n};
                __builtin_prefetch(z.vec+link.b(),0,2);
            };
            for(V j=0;j<3;++j)offer(used+j,h.small[j]);
            used+=min(3u,h.n);
            if(used>=B)consume();
            for(V j=3;j<h.n;++j){
                auto z=h.extra[j-3];if(lower+z.shift>upper)continue;
                offer(used++,z);if(used>=B)consume();
            }
        }
        if(used)consume();
        if(count<k&&gate<INF)return false;
        if(!ready)reduce();
        out.reserve(count);
        for(V i=0;i<count;++i)out.emplace_back(Key::length(best[i]),Key::id(best[i]));
        return true;
    }
    template<bool Track=false>Answer ask(V q,V k){
        if(!q||q>=address.size()||!k)throw invalid_argument("invalid query");
        if(!posts)return {};
        Answer out;
        bool ok=k<=12?eval<16,Track,8>(q,k,out):k<=32?eval<32,Track,16>(q,k,out):
            k<=64&&eval<64,Track,16>(q,k,out);
        if(ok)return out;
        if constexpr(Track)++log.wide;
        return inverse.finish<Track>(*this,q,k,frontier::Method::inverse,out);
    }
};
} // namespace lab::waypoint
