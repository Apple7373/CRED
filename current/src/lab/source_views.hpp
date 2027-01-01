#pragma once
#include "staging.hpp"
// Small source groups own no objects. They only select the cross-region
// loops and the scalar stopping lower bounds for the existing target owners.
namespace lab::source_views {
using U=uint64_t;
using Term=Transfer::Term;
using Row=Transfer::Row;
enum Mode:V{staged,root,bounds,terms,both,eight};
inline constexpr const char* names[]={"staged","root","bounds","terms","both","eight"};
inline V count(V mode){return mode==root?1:mode==eight?8:4;}
struct Split {
    const PortalMap& map;
    struct Axis{V coord=0;D low=0,spread=0;};
    struct Group{V owner=0;vector<V> members,contact;};
    vector<D> mu;
    vector<Group> groups;
    vector<vector<V>> border;
    vector<V> group;
    const D* row(V x)const{return map.arm.data()+map.node[x].arm;}
    Axis largest(const vector<V>& members,V width)const{
        Axis ans;
        for(V j=0;j<width;++j){
            D low=INF,high=0;
            for(V x:members){
                D d=row(x)[j]-mu[x];low=min(low,d);high=max(high,d);
            }
            if(high-low>ans.spread)ans={j,low,high-low};
        }
        return ans;
    }
    void split(V c,vector<V>&& v,V k){
        Axis a;
        if(k>=2&&v.size()>=2)a=largest(v,map.cells[c].port.size());
        if(!a.spread){
            V j=PortalMap::limit(groups.size());
            for(V x:v)group[x]=j;
            groups.push_back({c,move(v),{}});return;
        }
        vector<V> left,right;
        D cut=a.low+a.spread/2;
        for(V x:v)(row(x)[a.coord]-mu[x]<=cut?left:right).push_back(x);
        check(!left.empty()&&!right.empty(),"invalid split");
        split(c,move(left),k/2);split(c,move(right),k-k/2);
    }
    Split(const Graph& g,const PortalMap& m,V k)
      :map(m),mu(m.node.size()),border(m.cells.size()),group(m.node.size()){
        check(k&&g.size()==group.size(),"missing source geometry");
        vector<vector<V>> members(m.cells.size());
        for(V x=1;x<group.size();++x){
            auto a=m.node[x];auto& p=m.cells[a.cell].port;
            members[a.cell].push_back(x);
            if(!p.empty())mu[x]=*min_element(row(x),row(x)+p.size());
        }
        groups.emplace_back();
        for(V i=1;i<members.size();++i)if(!members[i].empty())split(i,move(members[i]),k);
        for(V x=1;x<group.size();++x){
            auto a=m.node[x];if(m.cells[a.cell].port.empty())continue;
            bool outer=!a.depth,inner=outer;
            for(auto e:g[x]){
                outer|=m.node[e.v].cell!=a.cell;
                inner|=group[e.v]!=group[x];
                if(outer)break;
            }
            if(outer)border[a.cell].push_back(x);
            if(inner)groups[group[x]].contact.push_back(x);
        }
    }
};
struct Metrics{
    U groups=0,roots=0,source=0,face=0,tests=0,arrivals=0,original=0,entries=0,terms=0;
    U rows=0,shorter=0,dropped=0,lifted=0,removed=0;
    V widest=0,longest=0;
};
struct Views{
    V mode;
    vector<V> group;
    vector<Row> rows;
    Metrics stats;
    double seconds=0;
    size_t bytes()const{
        size_t n=sizeof(*this)+group.capacity()*sizeof(V)+rows.capacity()*sizeof(Row);
        for(auto& r:rows)n+=r.targets.capacity()*sizeof(Transfer::Entry)+r.pairs.capacity()*sizeof(Term);
        return n;
    }
    Views(const Graph& g,const LiftMaps& maps,V choice)
      :mode(choice){
        check(choice<=eight&&maps.maps.size()==1,"bad group option");
        if(!choice)return;
        auto time=now();auto& m=*maps.maps[0];auto& table=*maps.rows[0];
        Split split(g,m,count(choice));
        auto& groups=split.groups;
        rows.resize(groups.size());stats.groups=groups.size()-1;
        vector<D> xx,zz;
        vector<uint8_t> keep;
        struct Pair{D floor;V dest,begin,end,rank;};
        vector<Pair> links;vector<Term> flat;
        const bool lift=choice!=terms,reduce=choice!=bounds;
        for(V i=1;i<groups.size();++i){
            auto& b=groups[i];V c=b.owner;
            auto& r=table.rows[c];auto& out=rows[i];out.stop=r.stop;
            V h=b.contact.size();
            stats.roots+=b.members.size();stats.source+=h;stats.widest=max(h,stats.widest);
            stats.arrivals+=r.targets.size();stats.original+=r.pairs.size();
            flat.clear();links.clear();
            for(V j=0;j<r.targets.size();++j){
                auto e=r.targets[j];V start=j?r.targets[j-1].end:0;
                V n=e.end-start;
                if(!n){++stats.dropped;continue;}
                auto& dest=split.border[e.cell];V l=dest.size();
                check(h&&l,"no contact witnesses");
                stats.face+=l;stats.tests+=U(h)*l;
                D floor=r.stop;auto p=r.pairs.data()+start;
                xx.resize(n);zz.resize(size_t(l)*n);
                for(V y=0;y<l;++y){
                    auto q=split.row(dest[y]);
                    for(V t=0;t<n;++t)zz[size_t(y)*n+t]=D(min<U>(r.stop,U(q[p[t].b])+p[t].d));
                }
                keep.assign(n,0);
                for(V x:b.contact){
                    auto a=split.row(x);
                    for(V t=0;t<n;++t){
                        D d=a[p[t].a];check(d>=split.mu[x]&&d<=INF,"bad contact value");
                        xx[t]=d-split.mu[x];
                    }
                    for(V y=0;y<l;++y){
                        auto v=zz.data()+size_t(y)*n;
                        V best=n;D d=r.stop;
                        for(V t=0;t<n;++t){
                            D u=xx[t]+v[t];
                            if(u<d){d=u;best=t;}
                        }
                        if(best!=n)keep[best]=1;
                        floor=min(floor,d);
                    }
                }
                if(floor>=r.stop){++stats.dropped;continue;}
                check(floor>=e.floor,"unsafe original bound");
                stats.lifted+=floor>e.floor;
                V first=PortalMap::limit(flat.size());
                for(V t=0;t<n;++t)if(!reduce||keep[t])flat.push_back(p[t]);
                V end=PortalMap::limit(flat.size());check(end>first,"uncovered group");
                stats.shorter+=end-first<n;
                links.push_back({lift?floor:e.floor,e.cell,first,end,j});
            }
            if(lift)sort(links.begin(),links.end(),[](const Pair& u,const Pair& v){
                return u.floor!=v.floor?u.floor<v.floor:u.rank<v.rank;
            });
            out.targets.reserve(links.size());out.pairs.reserve(flat.size());
            for(auto e:links){
                out.pairs.insert(out.pairs.end(),flat.begin()+e.begin,flat.begin()+e.end);
                out.targets.push_back({e.dest,e.floor,PortalMap::limit(out.pairs.size())});
            }
            stats.entries+=out.targets.size();stats.terms+=out.pairs.size();
            stats.longest=max(stats.longest,V(out.targets.size()));
            stats.rows+=out.targets.size()*b.members.size();
            stats.removed+=(r.pairs.size()-out.pairs.size())*b.members.size();
        }
        group=move(split.group);seconds=now()-time;
    }
};
struct Index:staging::Index{
    const Views& views;
    Index(const Core& c,const FastMap& f,const residence::Plan& shape,const Views& v,
          const vector<V>& live):staging::Index(c,f,shape,live),views(v){
        // The second layer slot is unused by a one-level owner.
        if(v.mode)for(V x=1;x<address.size();++x)address[x].cell[1]=v.group[address[x].x];
    }
    size_t bytes()const{
        return staging::Index::bytes()+(views.mode?sizeof(*this)-sizeof(staging::Index)+views.bytes():0);
    }
    template<V N,bool Track,V B>
    bool evaluate(V q,V k,Answer& out){
        static_assert(B>0);
        auto& a=address[q];auto& m=*maps.maps[0];V home=a.cell[0];
        auto& cell=m.cells[home];auto& row=views.rows[a.cell[1]];
        auto src=m.arm.empty()?nullptr:m.arm.data()+a.arm[0];
        U offset=0,gate=INF;
        if(!cell.port.empty()){
            offset=U(a.shift)+*min_element(src,src+cell.port.size());
            gate=min<U>(INF,offset+row.stop);
        }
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
        auto warm=[](const Request& q){__builtin_prefetch(q.item.vec+q.list->b,0,2);};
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
        if(!cell.port.empty()){
            V prev=0;
            for(size_t i=0;i<row.targets.size();++i){
                auto e=row.targets[i];
                U lower=offset+e.floor;if(lower>upper)break;
                if(i+6<row.targets.size())__builtin_prefetch(&head[row.targets[i+6].cell],0,2);
                auto& h=head[e.cell];V num=e.end-prev;
                if constexpr(Track){
                    ++log.reads;log.live+=h.n;
                    stats.empty+=!h.n;stats.overflow+=h.n>3;stats.candidates+=h.n;
                }
                if(!num)continue;
                auto seq=row.pairs.data()+prev;prev=e.end;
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
            if(used)eval(jobs,used);
        }
        if(count<k&&gate<INF)return false;
        if(!ready)reduce();
        out.reserve(count);
        for(V i=0;i<count;++i)out.emplace_back(Key::length(best[i]),Key::id(best[i]));
        return true;
    }
    template<bool Track=false>Answer search(V q,V k){
        if(!views.mode)return staging::Index::query<4,Track>(q,k);
        if(!q||q>=address.size()||!k)throw invalid_argument("invalid query");
        if(!posts)return {};
        Answer out;
        bool ok=k<=12?evaluate<16,Track,8>(q,k,out):
                k<=32?evaluate<32,Track,16>(q,k,out):
                k<=64&&evaluate<64,Track,16>(q,k,out);
        if(ok)return out;
        if constexpr(Track)++log.wide;
        return inverse.finish<Track>(*this,q,k,frontier::Method::inverse,out);
    }
};
} // namespace lab::source_views
