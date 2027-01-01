#pragma once
#include "essential_rank.hpp"
#include "sieve.hpp"
#include "flat_cursor.hpp"
#include "floor.hpp"
#ifdef __SSE4_1__
#include <immintrin.h>
#endif
// Rank-optimal clipped cross-region tables. The compiler consumes the
// geometric label index, never the independent original-road distance dump.
// Only the source side has group padding. On the destination side three
// trailing words suffice for every group, including the last real column.
namespace lab::rank_rows {
using U=uint64_t;
using I=int64_t;
using Map=obligations::Map;
using Rank=obligations::Rank;
using Mode=residence::Mode;
enum Method:V{fixed,hubs,chain,serial,pairwise,vector4,native};
inline constexpr const char* names[]={"fixed","hubs","chain","serial","pair","vector","native"};
struct Layout {
    struct Link{
        V mark;
        uint16_t dest,slot;
        D floor()const{return mark&0xffffff;}
        V width()const{return mark>>24;}
    };
    static_assert(sizeof(Link)==8);
    struct Point{V source=0;D first=0,gate=INF;};
    struct Row{V start=0,size=0,words=0;};
    struct Stats{
        U cells=0,targets=0,original=0,terms=0,anchors=0,equalities=0,faces=0,forced=0,clipped=0,fallback=0;
        U words_a=0,words_b=0,extra=0,proof=0,checks=0,pad=0,within4=0,within2=0;
        V max_a=0,max_b=0,max_rank=0;
        double geom_s=0,rank_s=0,hub_s=0,compile_s=0,expand_s=0,seconds=0;
    } stats;
    vector<Point> point;
    vector<Row> row;
    vector<Link> links;
    vector<D> a;
    unique_ptr<Map> store;
    unique_ptr<FastMap> fast;
    unique_ptr<residence::Plan> plan;
    unique_ptr<flat_cursor::Program> classic;
    V type,coverage;
    struct Frame{
        vector<V> vertices;
        vector<vector<D>> price;
        vector<vector<D>> left,right;
        V nw()const{return left.empty()?0:PortalMap::limit(left[0].size());}
        V mw()const{return right.empty()?0:PortalMap::limit(right[0].size());}
    };
    // Each stored operand is at most INF = 2^31 - 1. Their unsigned
    // sum cannot wrap. Scores at or above INF are never admitted.
    static V stride(V width){return (width+3)&~3u;}
    static D bounded(I v){
        if(v<0)throw logic_error("negative factor after translation");
        return D(min<I>(v,INF));
    }
    void append(V src,V dst,const Transfer::Row& r,V first,V last,D floor,
                Frame& x,Frame& y,const vector<D>& radius){
        auto n=V(x.vertices.size()),m=V(y.vertices.size());
        check(n&&m&&last>first,"empty contact block");
        V position=y.mw(),width=last-first;
        auto direct=[&](){
            for(V t=first;t<last;t++){
                auto e=r.pairs[t];
                for(V i=0;i<n;i++)x.left[i].push_back(bounded(I(x.price[i][e.a])+e.d));
                for(V j=0;j<m;j++)y.right[j].push_back(y.price[j][e.b]);
            }
        };
        if(type==chain)direct();
        else{
            essential::Matrix k(n,m);
            for(V i=0;i<n;i++){
                D lim=min(INF-1,radius[x.vertices[i]]);
                for(V t=first;t<last;t++){
                    auto e=r.pairs[t];I left=I(x.price[i][e.a])+e.d-lim;
                    if(left>0)continue;
                    for(V j=0;j<m;j++)k.at(i,j)=min(k.get(i,j),left+y.price[j][e.b]);
                }
            }
            for(I z:k.a)stats.equalities+=z<=0;
            essential::Model model(k);essential::Search rank(model,100000);
            stats.anchors+=model.n;
            if(!model.n||rank.upper.size()>width||rank.stopped){
                direct();++stats.fallback;
            }else{
                auto factors=model.expand(rank.upper);width=factors.size();
                check(width&&width==rank.lower,"uncertified rank");
                stats.proof+=rank.lower;stats.forced+=rank.clique.size();
                stats.checks+=U(width)*n*m;
                for(auto& term:factors){
                    I z=*min_element(term.v.begin(),term.v.end());
                    for(V i=0;i<n;i++){
                        I v=I(min(INF-1,radius[x.vertices[i]]))+term.u[i]+z;
                        x.left[i].push_back(bounded(v));
                    }
                    for(V j=0;j<m;j++)y.right[j].push_back(bounded(term.v[j]-z));
                }
            }
        }
        check(width<=255&&position<=UINT16_MAX&&dst<=UINT16_MAX,"packed field overflow");
        V step=stride(width);
        for(auto& u:x.left)u.insert(u.end(),step-width,INF);
        if(floor>0xffffff){++stats.clipped;floor=0xffffff;}
        links.push_back({floor|(width<<24),uint16_t(dst),uint16_t(position)});
        ++row[src].size;row[src].words+=step;
        ++stats.targets;stats.terms+=width;stats.pad+=step-width;stats.max_rank=max(stats.max_rank,width);
        stats.within4+=width<=4;stats.within2+=width<=2;
    }
    static void flatten(D* out,V length,const vector<vector<D>>& data,const D* dist){
        if(!length)return;
        fill_n(out,length,INF);
        for(V j=0;j<data.size();++j){
            D delta=dist[j];auto x=data[j].data();
            for(V k=0;k<length;++k)out[k]=min(out[k],D(delta+x[k]));
        }
    }
    Layout(const Graph& g,const Core& c,const Hierarchy& tree,V size,V cap,V H,V method)
         :type(method),coverage(H){
        auto start=now();
        check(type<=serial&&H,"expected one of four static layouts");
        store=make_unique<Map>(tree,c.g,size);
        auto& m=*store->maps[0];row.resize(m.cells.size());
        stats.cells=row.size()-1;
        auto shape=now();stats.geom_s=shape-start;
        if(method==fixed){
            auto& f=*(store->rows[0]=make_unique<Factor>(m,cap,1,true,false,relay::Policy::ball));
            store->refs[0]=&f;
            Floors profile;profile.apply(f,c.g);
            stats.hub_s=now()-shape;
        }else{
            auto& f=*store->rows[0];
            Rank radius(c,m,H);stats.rank_s=radius.seconds;
            vector<Frame> frames(m.cells.size());
            auto begin=now();
            {
                sieve::Sieve compiler(c,f,*store->far,radius.threshold);
                for(V b=1;b<m.cells.size();++b)f.rows[b]=compiler.produce<true>(b);
                compiler.seal(c);
                for(V b=1;b<m.cells.size();++b){
                    auto& u=frames[b];u.vertices=move(compiler.frames[b].ids);
                    stats.faces+=u.vertices.size();
                    if(type<=hubs)continue;
                    u.left.resize(u.vertices.size());u.right.resize(u.vertices.size());
                    for(V x:u.vertices){
                        auto& dest=u.price.emplace_back();
                        auto s=m.arm.data()+m.node[x].arm;
                        if(f.expand(b,s,dest)==s)dest.assign(s,s+m.cells[b].port.size());
                    }
                }
            }
            stats.original=f.pairs;
            stats.hub_s=now()-begin;
            auto build=now();
            // The hierarchy and distances are still intact. Compute each
            // root-to-contact distance only once, shared by all column groups.
            vector<V> at(m.node.size());
            vector<D> local;
            point.resize(m.node.size());
            U count=0;
            for(V x=1;x<m.node.size();++x)count+=frames[m.node[x].cell].vertices.size();
            if(method>hubs)local.reserve(PortalMap::limit(count));
            for(V x=1;x<m.node.size();++x){
                auto node=m.node[x];auto& frame=frames[node.cell];auto& p=point[x];
                V h=m.cells[node.cell].port.size();
                if(h){
                    auto w=m.arm.data()+node.arm;
                    p.first=*min_element(w,w+h);
                }
                at[x]=PortalMap::limit(local.size());
                for(V contact:frame.vertices){
                    D d=m.same(x,contact);
                    p.gate=min<U>(p.gate,U(d)+radius.threshold[contact]+1);
                    if(method>hubs)local.push_back(d);
                }
            }
            if(method>hubs){
                links.reserve(f.targets);
                for(V b=1;b<m.cells.size();++b){
                    row[b].start=PortalMap::limit(links.size());
                    auto& records=f.rows[b];V pos=0;
                    for(auto e:records.targets){
                        append(b,e.cell,records,pos,e.end,e.floor,frames[b],frames[e.cell],radius.threshold);
                        pos=e.end;
                    }
                    check(pos==records.pairs.size()&&row[b].words==frames[b].nw(),"row size");
                }
                check(links.size()==f.targets,"incorrect row count");
                for(auto& v:frames)vector<vector<D>>().swap(v.price);
                // None of the columns from the old relay dictionary are
                // needed for these two new tables. Keep the upper labels
                // used by inverse queries, and all within-region paths.
                for(auto& x:f.rows)x=Transfer::Row{};
                for(auto& y:f.book)y=Factor::Plan{};
                f.targets=f.pairs=0;f.words=m.arm.size();
            }
            stats.compile_s=now()-build;
            if(method>hubs){
                auto expand=now();
                store->frozen();lineage::expand(*store,lineage::Method::minimax);
                ListWidth widths(m,frames);
                for(V b=1;b<m.cells.size();b++){
                    auto& w=widths.list[b];
                    stats.max_b=max(stats.max_b,w.target);
                    stats.max_a=max(stats.max_a,row[b].words);
                    for(V i=row[b].start;i<row[b].start+row[b].size;++i){
                        auto& e=links[i];
                        V position=widths.list[e.dest].prefix+e.slot;
                        check(position<=UINT16_MAX&&position+e.width()<=widths.list[e.dest].prefix+widths.list[e.dest].target,
                              "destination offset");
                        e.slot=uint16_t(position);
                    }
                }
                U words=0,other=0;
                for(V x=1;x<m.node.size();++x){
                    auto& loc=m.node[x];auto& b=widths.list[loc.cell];
                    words+=row[loc.cell].words;other+=loc.depth+b.prefix+b.target+3;
                }
                stats.words_a=words;stats.words_b=other;
                vector<D> target(PortalMap::limit(other),INF);
                a.resize(PortalMap::limit(words));
                V left=0,right=0;
                for(V x=1;x<m.node.size();++x){
                    auto& z=m.node[x];V id=z.cell;
                    auto& block=frames[id];auto& b=widths.list[id];
                    auto old=m.arm.data()+z.arm;
                    D* d=target.data()+right;
                    copy_n(old-z.depth,z.depth+b.prefix,d);z.arm=right+z.depth;
                    right=z.arm+b.prefix;
                    auto range=block.vertices.empty()?nullptr:local.data()+at[x];
                    if(b.target)flatten(target.data()+right,b.target,block.right,range);
                    right+=b.target+3;
                    point[x].source=left;
                    if(row[id].words)flatten(a.data()+left,row[id].words,block.left,range);
                    left+=row[id].words;
                }
                check(left==words&&right==other,"unfilled tables");
                m.arm.swap(target);stats.expand_s=now()-expand;
            }
        }
        if(method<=hubs){
            auto& f=*store->rows[0];stats.targets=f.targets;stats.terms=stats.original=f.pairs;
            auto expand=now();
            store->frozen();lineage::expand(*store,lineage::Method::minimax);
            classic=make_unique<flat_cursor::Program>(*store);
            stats.expand_s=now()-expand;
        }
        fast=make_unique<FastMap>(g,*store,0);
        plan=make_unique<residence::Plan>(*store);
        stats.seconds=now()-start;
    }
    struct ListWidth{
        struct Width{V prefix,target;};
        vector<Width> list;
        ListWidth(const PortalMap& m,const vector<Frame>& frame):list(frame.size()){
            for(V i=1;i<list.size();++i){
                auto& b=m.cells[i];list[i]={PortalMap::limit(b.port.size()+2*b.trace),frame[i].mw()};
                for(auto& f:frame[i].right)check(f.size()==list[i].target,"mixed width");
            }
        }
    };
    size_t auxiliary()const{
        return sizeof(*this)+row.capacity()*sizeof(Row)+point.capacity()*sizeof(Point)+
               links.capacity()*sizeof(Link)+4*a.capacity();
    }
};
struct Usual:flat_cursor::Index{
    const Layout& owner;
    Usual(const Core& c,const Layout& plan,const vector<V>& ids)
        :flat_cursor::Index(c,*plan.fast,*plan.plan,*plan.classic,ids,flat_cursor::start),owner(plan){
        if(plan.type==hubs)for(V x=1;x<address.size();++x){
            auto& r=address[x];r.cell[2]=min(INF,r.shift+plan.point[r.x].gate);
        }
    }
    template<bool Track=false>Answer ask(V q,V k){return search<flat_cursor::start,Track>(q,k);}
    size_t bytes()const{return sizeof(*this)-sizeof(flat_cursor::Index)+flat_cursor::Index::bytes()+owner.auxiliary();}
};
// The positive weights and INF limit ensure every sum fits in an unsigned
// 32-bit lane. Extra source lanes are INF even if the destination belongs
// to another formula. No speculative four-lane load may leave its row.
template<V M>inline D score(const D* p,const D* q,V len){
    static_assert(M>=chain&&M<=native);
    if constexpr(M==serial){
        D best=INF;for(V j=0;j<len;++j)best=min(best,D(p[j]+q[j]));return best;
    }
    if constexpr(M==pairwise){
        D best=min(D(p[0]+q[0]),D(p[1]+q[1]));
        for(V j=2;j<len;++j)best=min(best,D(p[j]+q[j]));return min(INF,best);
    }
#ifdef __SSE4_1__
    auto load=[](const D* a,const D* b){
        return _mm_add_epi32(_mm_loadu_si128(reinterpret_cast<const __m128i*>(a)),
                             _mm_loadu_si128(reinterpret_cast<const __m128i*>(b)));
    };
    auto v=load(p,q);
    for(V j=4;j<len;j+=4)v=_mm_min_epu32(v,load(p+j,q+j));
    v=_mm_min_epu32(v,_mm_srli_si128(v,8));
    v=_mm_min_epu32(v,_mm_srli_si128(v,4));
    return min(INF,D(_mm_cvtsi128_si32(v)));
#else
    D best=INF;for(V j=0;j<len;++j)best=min(best,D(p[j]+q[j]));return best;
#endif
}
template<V M>struct Reader:staging::Index{
    const Layout& layout;
    struct Job{Item z;const D* left;uint16_t slot,n;};
    Reader(const Core& c,const Layout& data,const vector<V>& ids)
        :staging::Index(c,*data.fast,*data.plan,ids,M==native?Mode::native:Mode::slab),layout(data){
        check(data.type==(M==chain?chain:serial),"layout mismatch");
        for(V x=1;x<address.size();++x){
            auto& a=address[x];auto& p=data.point[a.x];auto& z=data.row[a.cell[0]];
            a.cell[1]=a.shift+p.first;a.cell[2]=min(INF,a.shift+p.gate);
            a.cell[3]=z.start;a.arm[1]=z.size;a.arm[2]=p.source;a.arm[3]=z.words;
        }
    }
    size_t bytes()const{
        return sizeof(*this)-sizeof(staging::Index)+staging::Index::bytes()+layout.auxiliary()+
               (M==native?layout.plan->bytes():0);
    }
    template<V N,bool Track,V B>bool eval(V q,V k,Answer& out){
        auto& x=address[q];auto& map=*maps.maps[0];
        V home=x.cell[0],end=x.arm[1];U start=x.cell[1],gate=x.cell[2];
        auto local=map.arm.data()+x.arm[0];
        auto links=end?layout.links.data()+x.cell[3]:nullptr;
        auto left=end?layout.a.data()+x.arm[2]:nullptr;
        for(V j=0;j<min(40u,end);j+=8)__builtin_prefetch(links+j,0,2);
        for(V j=0;j<min(128u,x.arm[3]);j+=16)__builtin_prefetch(left+j,0,2);
        __builtin_prefetch(local,0,2);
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
            if(i+6<end)__builtin_prefetch(&head[links[i+6].dest],0,2);
            const auto& h=head[link.dest];uint16_t n=uint16_t(link.width());
            if constexpr(Track){
                ++log.reads;log.live+=h.n;stats.empty+=!h.n;stats.overflow+=h.n>3;stats.candidates+=h.n;
            }
            auto offer=[&](V p,const Item& z){
                jobs[p]={z,left,link.slot,n};
                __builtin_prefetch(z.vec+link.slot,0,2);
            };
            for(V j=0;j<3;++j)offer(used+j,h.small[j]);
            used+=min(3u,h.n);
            if(used>=B)consume();
            for(V j=3;j<h.n;++j){
                auto z=h.extra[j-3];if(lower+z.shift>upper)continue;
                offer(used++,z);if(used>=B)consume();
            }
            left+=Layout::stride(n);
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
} // namespace lab::rank_rows
