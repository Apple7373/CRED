#pragma once
#include "directed_graph.hpp"

namespace lab::dr {
// Minimum vertex cover of the indispensable exit-entry pairs. A star is
// charged one addition at query time. Single-edge stars keep their scalar.
// Expose the matching as a checkable lower bound on the number of stars.
struct Stars{
    struct Edge{V a,b;Cost w;};
    vector<V> left,right;
    vector<char> use_a,use_b;
    V cardinality=0;
    Stars(V n,V m,const vector<Edge>& edges):left(n,UINT32_MAX),right(m,UINT32_MAX),use_a(n,1),use_b(m){
        vector<vector<V>> adj(n);
        for(auto [a,b,w]:edges)adj[a].push_back(b);
        vector<V> seen(m);
        auto aug=[&](auto&& self,V a,V s)->bool{
            for(V b:adj[a])if(seen[b]!=s){
                seen[b]=s;
                if(right[b]==UINT32_MAX||self(self,right[b],s)){
                    right[b]=a;left[a]=b;return true;
                }
            }
            return false;
        };
        for(V a=0;a<n;++a)cardinality+=aug(aug,a,a+1);
        vector<V> todo;
        for(V a=0;a<n;++a)if(left[a]==UINT32_MAX){use_a[a]=0;todo.push_back(a);}
        for(size_t i=0;i<todo.size();++i){
            V a=todo[i];
            for(V b:adj[a])if(!use_b[b]&&left[a]!=b){
                use_b[b]=1;V y=right[b];check(y!=UINT32_MAX,"augmenting path remains");
                if(use_a[y]){use_a[y]=0;todo.push_back(y);}
            }
        }
        check(count(use_a.begin(),use_a.end(),1)+count(use_b.begin(),use_b.end(),1)==cardinality,"cover mismatch");
        for(auto e:edges)check(use_a[e.a]||use_b[e.b],"uncovered pair");
    }
};
struct RegionMap {
    struct Coord{V cell=0,pos=0;};
    struct Term{V x,y;Cost mid;};
    struct Target{Cost floor;V cell,end;};
    struct Region{
        V n=0;vector<Cost> local,col,mu;
        vector<Term> terms;vector<Target> row;
        V column() {
            size_t p=col.size();
            if(p+n>UINT32_MAX)throw overflow_error("too many local columns");
            col.resize(p+n,inf);return V(p);
        }
        Cost& at(V x,V y){return local[size_t(x)*n+y];}
        Cost at(V x,V y)const{return local[size_t(x)*n+y];}
    };
    struct Boundary{
        struct Port{V pos,id,col;};
        vector<Port> enter,exit;
        vector<V> all;
        vector<Stars::Edge> corrections;
        // Ordered column offsets with their nonnegative residual weights.
        // A hash match alone is never used as a proof of equality.
        map<vector<pair<V,Cost>>,V> dictionary;
    };
    struct Work{
        size_t boundaries=0,entries=0,exits=0,cross=0,overlay_arcs=0,corrections=0,reentries=0;
        size_t pairs=0,raw=0,essential=0,stars=0,terms=0,compiled=0,columns=0;
        size_t combo=0,both_better=0,only_one=0,star_alone=0,unique=0;
        double split_s=0,local_s=0,global_s=0;
    } work;
    vector<Coord> loc;
    vector<Region> cell;
    bool reduce,cover;
    explicit RegionMap(const Digraph& g,V cap,bool prune=true,bool group=true,vector<vector<V>> given={}):
        loc(g.size(),{UINT32_MAX,0}),reduce(prune),cover(group){
        valid(g);
        auto start=now();
        if(given.empty())given=move(Split(g,cap).blocks);
        cell.resize(given.size());
        for(V b=0;b<given.size();++b){
            auto& r=cell[b];r.n=given[b].size();check(r.n&&r.n<=cap,"bad region size");
            for(V j=0;j<r.n;++j){
                V x=given[b][j];check(x&&x<g.size()&&loc[x].cell==UINT32_MAX,"bad ownership");loc[x]={b,j};
            }
        }
        for(V x=1;x<g.size();++x)check(loc[x].cell!=UINT32_MAX,"missing core vertex");
        work.split_s=now()-start;start=now();
        vector<Boundary> ports(cell.size());
        vector<char> in(g.size()),out(g.size());
        vector<V> pid(g.size()),who{0};
        for(V x=1;x<g.size();++x)for(auto e:g[x])if(loc[x].cell!=loc[e.y].cell){
            ++work.cross;in[e.y]=out[x]=1;
        }
        for(V x=1;x<g.size();++x)if(in[x]||out[x]){
            pid[x]=who.size();who.push_back(x);
            auto& p=ports[loc[x].cell];p.all.push_back(x);
            if(in[x])p.enter.push_back({loc[x].pos,pid[x],0});
            if(out[x])p.exit.push_back({loc[x].pos,pid[x],0});
        }
        work.boundaries=who.size()-1;
        Digraph overlay(who.size());
        for(V b=0;b<cell.size();++b){
            auto& r=cell[b];auto& p=ports[b];V n=r.n;
            r.local.resize(size_t(n)*n,inf);r.mu.resize(n,inf);
            work.entries+=p.enter.size();work.exits+=p.exit.size();
            vector<vector<Arc>> local(n);
            for(V j=0;j<n;++j){
                V x=given[b][j];
                for(auto [y,w]:g[x]){
                    if(loc[y].cell!=b)overlay[pid[x]].push_back({pid[y],w});
                    else local[j].push_back({loc[y].pos,w});
                }
            }
            Best heap;
            for(V s=0;s<n;++s){
                Cost* d=r.local.data()+size_t(s)*n;
                d[s]=0;heap.emplace_back(0,s);
                while(!heap.empty()){
                    auto [val,v]=heap.front();pop_heap(heap.begin(),heap.end(),greater<Item>());heap.pop_back();
                    if(val!=d[v])continue;
                    for(auto [u,w]:local[v])if(val+w<d[u]){
                        d[u]=val+w;heap.emplace_back(d[u],u);push_heap(heap.begin(),heap.end(),greater<Item>());
                    }
                }
            }
            for(V x:p.all)for(V y:p.all)if(x!=y){
                Cost d=r.at(loc[x].pos,loc[y].pos);if(d<inf)overlay[pid[x]].push_back({pid[y],d});
            }
            for(auto& a:p.exit){
                a.col=r.column();
                for(V x=0;x<n;++x){Cost d=r.at(x,a.pos);r.col[a.col+x]=d;r.mu[x]=min(r.mu[x],d);}
            }
            for(auto& a:p.enter){
                a.col=r.column();
                for(V x=0;x<n;++x)r.col[a.col+x]=r.at(a.pos,x);
            }
        }
        for(auto& a:overlay)work.overlay_arcs+=a.size();
        work.local_s=now()-start;start=now();
        vector<char> is_in(who.size());
        for(V i=1;i<who.size();++i)is_in[i]=in[who[i]];
        Oracle walk(overlay);vector<V> stamp(cell.size(),UINT32_MAX);
        vector<vector<Cost>> dist;
        for(V b=0;b<cell.size();++b){
            auto& src=ports[b];auto& r=cell[b];if(src.exit.empty())continue;
            dist.resize(src.exit.size());vector<pair<Cost,V>> todo;
            vector<Cost> lower(cell.size(),inf);
            for(V i=0;i<src.exit.size();++i){
                auto a=src.exit[i];walk.ask(a.id,UINT32_MAX);
                dist[i]=walk.d;
                for(V v:walk.used)if(is_in[v]){
                    V d=loc[who[v]].cell;
                    if(d==b)continue;
                    if(stamp[d]!=b){stamp[d]=b;todo.emplace_back(inf,d);}
                    lower[d]=min(lower[d],walk.d[v]);
                }
                for(auto y:src.enter)if(walk.d[y.id]<r.at(a.pos,y.pos))
                    src.corrections.push_back({a.pos,y.pos,walk.d[y.id]});
            }
            for(auto& [w,d]:todo)w=lower[d];
            sort(todo.begin(),todo.end());
            for(auto [lb,d]:todo)compile(b,d,lb,src,ports[d],dist);
        }
        // Keep the original internal matrices immutable for every pruning
        // comparison. Apply leave-and-return paths only after compiling all rows.
        for(V b=0;b<cell.size();++b){
            auto& r=cell[b];auto& p=ports[b];if(p.corrections.empty())continue;
            work.corrections+=p.corrections.size();auto origin=r.local;
            for(auto [a,z,w]:p.corrections)for(V x=0;x<r.n;++x){
                Cost start=origin[size_t(x)*r.n+a]+w;if(start>=inf)continue;
                Cost* row=r.local.data()+size_t(x)*r.n;
                auto v=origin.data()+size_t(z)*r.n;
                for(V y=0;y<r.n;++y)row[y]=min(row[y],start+v[y]);
            }
            for(size_t i=0;i<origin.size();++i)work.reentries+=(origin[i]!=r.local[i]);
        }
        for(auto& r:cell)work.columns+=r.col.size();
        work.global_s=now()-start;
    }
    pair<V,Cost> intern(Region& r,Boundary& where,vector<pair<V,Cost>>& sig){
        Cost base=inf;
        for(auto& [j,w]:sig)base=min(base,w);
        for(auto& [j,w]:sig)w-=base;
        auto [it,created]=where.dictionary.try_emplace(sig,0);
        if(created){
            ++work.unique;
            V t=r.column();it->second=t;
            for(auto [j,w]:sig){
                auto p=r.col.data()+j;
                for(V x=0;x<r.n;++x)r.col[t+x]=min(r.col[t+x],p[x]+w);
            }
        }
        return {it->second,base};
    }
    void compile(V b,V d,Cost lb,Boundary& u,Boundary& v,const vector<vector<Cost>>& dist){
        ++work.pairs;
        auto& r=cell[b];auto& s=cell[d];
        auto& a=u.exit;auto& z=v.enter;
        vector<Stars::Edge> edges;
        for(V i=0;i<a.size();++i)for(V j=0;j<z.size();++j){
            Cost w=dist[i][z[j].id];if(w==inf)continue;
            ++work.raw;
            bool omit=false;
            if(reduce){
                for(V t=0;t<a.size();++t)if(t!=i&&r.at(a[i].pos,a[t].pos)+dist[t][z[j].id]<=w){
                    omit=true;break;
                }
                if(!omit)for(V t=0;t<z.size();++t)if(t!=j&&dist[i][z[t].id]+s.at(z[t].pos,z[j].pos)<=w){
                    omit=true;break;
                }
            }
            if(!omit)edges.push_back({i,j,w});
        }
        check(!edges.empty(),"all exit-entry pairs removed");work.essential+=edges.size();
        auto solo=[&](Stars::Edge e){r.terms.push_back({a[e.a].col,z[e.b].col,e.w});++work.star_alone;};
        size_t before=r.terms.size();
        if(edges.size()==1){solo(edges[0]);++work.stars;++work.only_one;}
        else if(!cover){for(auto e:edges)solo(e);}
        else{
            Stars h(a.size(),z.size(),edges);work.stars+=h.cardinality;
            vector<vector<V>> by(a.size()+z.size());vector<char> qa(a.size()),qz(z.size());
            for(V i=0;i<edges.size();++i){
                auto e=edges[i];qa[e.a]=qz[e.b]=1;
                by[h.use_a[e.a]?e.a:a.size()+e.b].push_back(i);
            }
            if(count(h.use_a.begin(),h.use_a.end(),1)&&count(h.use_b.begin(),h.use_b.end(),1))++work.combo;
            if(h.cardinality<min(count(qa.begin(),qa.end(),1),count(qz.begin(),qz.end(),1)))++work.both_better;
            for(V c=0;c<by.size();++c){
                if(by[c].empty())continue;
                if(by[c].size()==1){solo(edges[by[c].front()]);continue;}
                ++work.compiled;
                vector<pair<V,Cost>> sig;sig.reserve(by[c].size());
                if(c<a.size()){
                    for(auto k:by[c]){auto e=edges[k];sig.emplace_back(z[e.b].col,e.w);}
                    auto [t,base]=intern(s,v,sig);
                    r.terms.push_back({a[c].col,t,base});
                }else{
                    for(auto k:by[c]){auto e=edges[k];sig.emplace_back(a[e.a].col,e.w);}
                    auto [t,base]=intern(r,u,sig);
                    r.terms.push_back({t,z[c-a.size()].col,base});
                }
            }
            check(r.terms.size()==before+h.cardinality,"invalid star compilation");
        }
        work.terms+=r.terms.size()-before;
        check(r.terms.size()<UINT32_MAX,"too many terms");
        r.row.push_back({lb,d,V(r.terms.size())});
    }
    static Cost product(const Region& r,const Region& s,V x,V y,V begin,V end){
        Cost m=inf;
        for(V i=begin;i<end;++i){
            auto t=r.terms[i];m=min(m,r.col[t.x+x]+t.mid+s.col[t.y+y]);
        }
        return m;
    }
    Cost distance(V x,V y)const{
        auto [b,i]=loc.at(x);auto [d,j]=loc.at(y);auto& r=cell[b];
        if(b==d)return r.at(i,j);
        V p=0;for(auto t:r.row){if(t.cell==d)return product(r,cell[d],i,j,p,t.end);p=t.end;}
        return inf;
    }
    size_t bytes()const{
        size_t z=sizeof(*this)+ext(loc)+ext(cell);
        for(auto& r:cell)z+=ext(r.local)+ext(r.col)+ext(r.mu)+ext(r.terms)+ext(r.row);
        return z;
    }
};
} // namespace lab::dr
