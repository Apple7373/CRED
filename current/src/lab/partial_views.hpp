#pragma once
#include "flat_cursor.hpp"
#include "source_views.hpp"
// Only the first L targets of the shared row can be specialized.
// The ownership of each object and the ordinary suffix do not change.
namespace lab::partial_views{
using U=uint64_t;
using Term=Transfer::Term;
using Program=flat_cursor::Program;
using Entry=Program::Entry;
enum Mode:V{staged,cursor,short_row,long_row,switch_short,switch_long};
inline constexpr const char* names[]={"staged","cursor","short","long","switch24","switch64"};
struct Prefix{
    struct Point{V first,n,pos;};
    struct Totals{U groups=0,before=0,pairs=0,kept=0,terms=0,raised=0,skip=0;} stats;
    vector<V> group,omit;
    vector<Point> points;
    vector<Entry> links;
    vector<Term> data;
    V limit;
    double seconds=0;
    Prefix(const Graph& g,const LiftMaps& m,const Program& ref,V budget,V clusters=8):limit(budget){
        auto start=now();
        check(ref.valid&&budget,"require compact tape and nonempty prefix");
        auto& map=*m.maps[0];auto& table=*m.rows[0];
        source_views::Split cut(g,map,clusters);
        points.resize(cut.groups.size());omit.resize(map.cells.size());
        struct Edge{D low;V target,begin,length,rank;};
        vector<Edge> tmp;
        vector<Term> line;
        vector<D> costs,at;
        vector<uint8_t> marked;
        stats.groups=points.size()-1;
        for(V c=1;c<map.cells.size();++c){
            auto& r=table.rows[c];
            V n=min<size_t>(budget,r.targets.size());
            if(n)omit[c]=r.targets[n-1].end;
        }
        for(V w=1;w<cut.groups.size();++w){
            auto& a=cut.groups[w];
            auto& r=table.rows[a.owner];auto& p=points[w];
            p={PortalMap::limit(links.size()),0,PortalMap::limit(data.size())};
            V k=min<size_t>(budget,r.targets.size());
            tmp.clear();line.clear();
            for(V j=0;j<k;++j){
                auto e=r.targets[j];V pos=j?r.targets[j-1].end:0,n=e.end-pos;
                ++stats.before;stats.pairs+=n;
                if(!n){++stats.skip;continue;}
                auto col=r.pairs.data()+pos;
                auto& b=cut.border[e.cell];V h=b.size();
                check(h&&!a.contact.empty(),"empty boundary");
                costs.resize(size_t(h)*n);at.resize(n);marked.assign(n,0);
                for(V y=0;y<h;++y){
                    auto v=cut.row(b[y]);
                    for(V t=0;t<n;++t)costs[size_t(y)*n+t]=D(min<U>(r.stop,U(v[col[t].b])+col[t].d));
                }
                D low=r.stop;
                for(V x:a.contact){
                    auto z=cut.row(x);
                    for(V t=0;t<n;++t)at[t]=z[col[t].a]-cut.mu[x];
                    for(V y=0;y<h;++y){
                        V used=n;D best=r.stop;
                        auto b=costs.data()+size_t(y)*n;
                        for(V t=0;t<n;++t)if(at[t]+b[t]<best){best=at[t]+b[t];used=t;}
                        if(used<n)marked[used]=1;
                        low=min(low,best);
                    }
                }
                if(low==r.stop){++stats.skip;continue;}
                check(low>=e.floor,"lower bound disagreement");
                stats.raised+=low>e.floor;
                auto first=PortalMap::limit(line.size());
                for(V t=0;t<n;++t)if(marked[t])line.push_back(col[t]);
                V count=PortalMap::limit(line.size())-first;
                check(count&&Program::fits(e.cell,count),"invalid projection");
                tmp.push_back({low,e.cell,first,count,j});
            }
            sort(tmp.begin(),tmp.end(),[](const Edge& a,const Edge& b){
                return a.low!=b.low?a.low<b.low:a.rank<b.rank;
            });
            p.n=tmp.size();
            for(auto u:tmp){
                V warm=line[u.begin].b;
                links.push_back({u.low,uint16_t(u.target),uint8_t(u.length),uint8_t(min(255u,warm))});
                data.insert(data.end(),line.begin()+u.begin,line.begin()+u.begin+u.length);
            }
        }
        group=move(cut.group);
        stats.kept=PortalMap::limit(links.size());stats.terms=PortalMap::limit(data.size());
        check(stats.before==stats.skip+stats.kept,"lost prefix");
        links.shrink_to_fit();data.shrink_to_fit();
        seconds=now()-start;
    }
    size_t bytes()const{
        return sizeof(*this)+points.capacity()*sizeof(Point)+data.capacity()*sizeof(Term)+
           links.capacity()*sizeof(Entry)+(group.capacity()+omit.capacity())*sizeof(V);
    }
};
struct Index:flat_cursor::Index{
    const Prefix* alt;
    U dense=0,suffix=0;
    Index(const Core& c,const FastMap& f,const residence::Plan& shape,const Program& p,
          const Prefix* q,const vector<V>& live,V policy)
      :flat_cursor::Index(c,f,shape,p,live,policy?flat_cursor::start:flat_cursor::staged),alt(q){
        check((q!=nullptr)==(policy>=short_row)&&p.valid,"wrong partial reader");
        if(!alt)return;
        for(V x=1;x<address.size();++x){
            auto& a=address[x];auto z=alt->points[alt->group[a.x]];
            a.pos[1]=z.first;a.pos[2]=z.n;a.pos[3]=z.pos;
        }
    }
    size_t bytes()const{
        return flat_cursor::Index::bytes()+(alt?sizeof(*this)-sizeof(flat_cursor::Index)+alt->bytes():0);
    }
    template<V N,bool Track,V B>bool specialized(V q,V k,Answer& out){
        auto& a=address[q];auto& m=*maps.maps[0];V home=a.cell[0];
        auto src=m.arm.empty()?nullptr:m.arm.data()+a.arm[0];
        U offset=a.cell[1],gate=a.cell[2];
        if constexpr(Track)++dense;
        V size=a.pos[2];
        const Entry* top=size?alt->links.data()+a.pos[1]:nullptr;
        const Term* data=size?alt->data.data()+a.pos[3]:nullptr;
        for(V i=0;i<min(40u,size);i+=8)__builtin_prefetch(top+i,0,2);
        if(size)for(V i=0;i<min<size_t>(64,alt->data.size()-a.pos[3]);i+=8)__builtin_prefetch(data+i,0,2);
        if(src)__builtin_prefetch(src,0,2);
        using Key=KeyOrder<true>;
        alignas(64) U best[N];V count=0;
        bool ready=false;D upper=D(gate);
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
                V j=k-1;
                while(j&&best[j-1]>key){best[j]=best[j-1];--j;}
                best[j]=key;upper=Key::length(best[k-1]);
            }else{
                best[count++]=key;
                if(count==N)reduce();
            }
        };
        auto& local=tier[0].cell[home];
        if constexpr(Track){++log.reads;log.live+=local.n;log.local+=local.n;}
        for(V j=1;j<=local.n;++j){
            auto& z=local.item(j);put(z.id,inside(0,q,src,z));
        }
        alignas(64) Request jobs[B+2];
        V used=0;
        auto eval=[&](const Request* rows,V length){
            if constexpr(Track){++stats.groups;stats.committed+=length;}
            for(V j=0;j<length;++j){
                auto p=rows[j];U score=INF;auto z=p.item;
                for(V u=0;u<p.n;++u){
                    auto r=p.list[u];
                    score=min(score,U(src[r.a])+r.d+z.vec[r.b]);
                }
                if constexpr(Track){
                    ++log.visits;log.terms+=p.n;
                    log.resident+=z.vec!=m.arm.data()+address[z.id].arm[0];
                }
                put(z.id,score+a.shift+z.shift);
            }
        };
        auto flush=[&](){
            eval(jobs,used);
            used=0;
        };
        auto scan=[&](const Entry* slim,const Term* terms,V length){
            V prev=0;
            for(V i=0;i<length;++i){
                auto e=slim[i];V num=e.n,b=e.warm,dest=e.cell;D low=e.floor;
                U lower=offset+low;if(lower>upper)break;
                if(i+6<length){
                    V follow=slim[i+6].cell;
                    __builtin_prefetch(&head[follow],0,2);
                }
                auto& h=head[dest];
                if constexpr(Track){
                    ++log.reads;log.live+=h.n;
                    stats.empty+=!h.n;stats.overflow+=h.n>3;stats.candidates+=h.n;
                }
                if(!num)continue;
                auto seq=terms+prev;prev+=num;
                __builtin_prefetch(seq,0,2);
                auto warm=[&](const Request& r){__builtin_prefetch(r.item.vec+b,0,2);};
                auto offer=[&](const Item& z){
                    if(lower+z.shift>upper)return;
                    auto& r=jobs[used++];r={z,seq,num};
                    warm(r);
                    if(used>=B)flush();
                };
                {
                    Request* p=jobs+used;
                    for(V u=0;u<3;++u)p[u]={h.small[u],seq,num};
                    for(V u=0;u<3;++u)warm(p[u]);
                    used+=min(3u,h.n);
                    if(used>=B)flush();
                }
                for(V u=3;u<h.n;++u)offer(h.extra[u-3]);
            }
        };
        if(size)scan(top,data,size);
        // Sorting is local to each range. A high prefix price never
        // certifies that the ordinary suffix can be skipped.
        if(a.arm[1]>alt->limit){
            auto row=program.links.data()+a.cell[3]+alt->limit;
            if(offset+row->floor<=upper){
                if constexpr(Track)++suffix;
                auto base=program.terms.empty()?nullptr:program.terms.data()+a.arm[2]+alt->omit[home];
                scan(row,base,a.arm[1]-alt->limit);
            }
        }
        if(used)eval(jobs,used);
        if(count<k&&gate<INF)return false;
        if(!ready)reduce();
        out.reserve(count);
        for(V i=0;i<count;++i)out.emplace_back(Key::length(best[i]),Key::id(best[i]));
        return true;
    }
    template<V ModeID,bool Track=false>Answer query(V q,V k){
        if constexpr(ModeID==staged)return flat_cursor::Index::search<flat_cursor::staged,Track>(q,k);
        if constexpr(ModeID==cursor)return flat_cursor::Index::search<flat_cursor::start,Track>(q,k);
        if(!q||q>=address.size()||!k)throw invalid_argument("invalid partial query");
        if(!posts)return {};
        if constexpr(ModeID>=switch_short){
            U count=k<=12?16:k<=32?32:64;
            if(16*U(posts)<count*(head.size()-1))
                return flat_cursor::Index::search<flat_cursor::start,Track>(q,k);
        }
        Answer out;
        bool ok=k<=12?specialized<16,Track,8>(q,k,out):
                k<=32?specialized<32,Track,16>(q,k,out):
                k<=64&&specialized<64,Track,16>(q,k,out);
        if(ok)return out;
        if constexpr(Track)++log.wide;
        return inverse.finish<Track>(*this,q,k,frontier::Method::inverse,out);
    }
};
} // namespace lab::partial_views
