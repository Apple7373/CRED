#pragma once
#include "relay.hpp"
#include "factor.hpp"
// Weighted terminal ranks for certifying the size of a strict neighborhood.
// Neither the geometry nor the weights depend on a realized active subset.
namespace lab::volume {
using U=uint64_t;
using List=vector<SweepKey>;
struct Group{
    V cell,first,last;
    V weight()const{return last-first;}
};
struct Slices{
    const Core& core;
    const PortalMap& m;
    V maximum;
    vector<vector<V>> member,groups,contact;
    vector<Group> part;
    vector<V> weight;
    U exposed=0,sites=0;
    Slices(const Core& c,const PortalMap& m,V limit=0)
      :core(c),m(m),maximum(limit),member(m.cells.size()),groups(m.cells.size()),contact(m.cells.size()){
        check(c.g.size()==m.node.size(),"expected the live core geometry");
        for(V id=1;id<c.id.size();++id)member[m.node[c.id[id]].cell].push_back(id);
        for(V v=1;v<c.g.size();++v){
            auto& node=m.node[v];V b=node.cell;
            if(m.cells[b].port.empty())continue;
            bool boundary=!node.depth;
            for(auto [y,w]:c.g[v])if(m.node[y].cell!=b){boundary=true;break;}
            if(boundary){contact[b].push_back(v);++exposed;}
        }
        for(V b=1;b<member.size();++b){
            if(m.cells[b].port.empty())continue;
            check(!contact[b].empty()&&!member[b].empty(),"empty exposed region");
            divide(b,0,V(member[b].size()));
        }
        for(auto& a:part)weight.push_back(a.weight());
    }
    D entry(V id,V i)const{
        auto& v=m.node[core.id[id]];
        return min(INF,m.arm[v.arm+i]+core.offset[id]);
    }
    void divide(V b,V lo,V hi){
        auto& a=member[b];V n=V(m.cells[b].port.size());
        if(maximum&&hi-lo>maximum){
            V split=0;D width=0;
            for(V t=0;t<n;++t){
                D small=INF,large=0;
                for(V j=lo;j<hi;++j){
                    D d=entry(a[j],t);small=min(small,d);large=max(large,d);
                }
                if(large-small>width){split=t;width=large-small;}
            }
            V mid=lo+(hi-lo)/2;
            nth_element(a.begin()+lo,a.begin()+mid,a.begin()+hi,[&](V x,V y){
                return pair{entry(x,split),x}<pair{entry(y,split),y};
            });
            divide(b,lo,mid);divide(b,mid,hi);return;
        }
        groups[b].push_back(PortalMap::limit(part.size()));
        part.push_back({b,lo,hi});
        sites+=n;
    }
};
struct Tally{
    U up=0,down=0,merges=0,keys=0,visits=0,duplicates=0,crossings=0,direct=0;
    V longest=0;
    double initial_s=0,pass_s=0,contact_s=0;
};
// A row ends immediately after the group that attains the requested
// cumulative population. One identity may be reachable through many paths.
struct Merge{
    const vector<V>& weight;
    V goal,serial=0;
    vector<V> mark;
    List out;
    Tally& log;
    Merge(const vector<V>& w,V h,Tally& log):weight(w),goal(h),mark(w.size()),log(log){
        check(goal>0,"nonpositive population target");
    }
    V trim(List& row){
        sort(row.begin(),row.end());
        V mass=0,count=0;
        for(auto z:row){
            if(z>=NO_SITE)break;
            ++count;mass+=weight[V(z)];
            if(mass>=goal)break;
        }
        row.resize(count);return mass;
    }
    void merge(List& a,V& mass,const List& b,D d){
        if(b.empty()||d>=INF)return;
        if(mass>=goal&&a.back()<=along(b.front(),d))return;
        if(++serial==0){fill(mark.begin(),mark.end(),0);++serial;}
        ++log.merges;
        size_t i=0,j=0;mass=0;out.clear();
        while(mass<goal){
            U x=i<a.size()?a[i]:NO_SITE,y=j<b.size()?along(b[j],d):NO_SITE;
            U z=min(x,y);
            if(z>=NO_SITE)break;
            i+=x==z;j+=y==z;++log.visits;
            V group=V(z);
            if(mark[group]==serial){++log.duplicates;continue;}
            mark[group]=serial;mass+=weight[group];out.push_back(z);
        }
        a.swap(out);
    }
};
struct Ranked{
    const Slices& s;
    bool upper;
    Tally log;
    vector<List> rows;
    vector<V> mass;
    Merge merge;
    Ranked(const Slices& a,const SweepGraph& net,V h,bool upper)
      :s(a),upper(upper),rows(net.n+1),mass(net.n+1),merge(a.weight,h,log){
        auto t=now();
        for(V j=0;j<s.part.size();++j){
            auto z=s.part[j];auto& ids=s.member[z.cell];auto& p=s.m.cells[z.cell].port;
            for(V i=0;i<p.size();++i){
                D d=upper?0:INF;
                for(V k=z.first;k<z.last;++k){
                    D v=s.entry(ids[k],i);
                    d=upper?max(d,v):min(d,v);
                }
                if(d<INF)rows[p[i]].push_back(site_key(j,d));
            }
        }
        for(V i=1;i<=net.n;++i){
            check(net.vertex[i]==i,"expected portal elimination order");
            mass[i]=merge.trim(rows[i]);
        }
        log.initial_s=now()-t;t=now();
        for(V u=1;u<=net.n;++u){
            for(auto e:net.down(u))merge.merge(rows[u],mass[u],rows[e.v],e.w);
            log.up+=rows[u].size();
        }
        for(V u=net.n;u;--u){
            for(auto e:net.up(u))merge.merge(rows[u],mass[u],rows[e.v],e.w);
            log.down+=rows[u].size();log.longest=max(log.longest,V(rows[u].size()));
            log.keys+=rows[u].capacity();log.crossings+=mass[u]>=h;
        }
        log.pass_s=now()-t;
    }
    // The upper anchors belong to exactly one owner for query purposes.
    // For contacts in the same cell, direct distances can bypass every
    // portal. Seed the affected groups explicitly, then merge all portals.
    void query(V x,List& row){
        auto& m=s.m;auto& z=m.node[x];V b=z.cell;
        auto& p=m.cells[b].port;auto& ids=s.member[b];row.clear();
        if(!z.depth){
            for(V i=0;i<p.size();++i)if(!m.arm[z.arm+i]){row=rows[p[i]];return;}
            throw logic_error("owned anchor without a zero-distance port");
        }
        for(V gid:s.groups[b]){
            auto& g=s.part[gid];D d=upper?0:INF;
            for(V j=g.first;j<g.last;++j){
                V y=ids[j];auto v=min(INF,m.same(x,s.core.id[y])+s.core.offset[y]);
                ++log.direct;d=upper?max(d,v):min(d,v);
            }
            if(d<INF)row.push_back(site_key(gid,d));
        }
        V sum=merge.trim(row);
        for(V i=0;i<p.size();++i)merge.merge(row,sum,rows[p[i]],m.arm[z.arm+i]);
    }
};

// L is an integer, strict threshold. A rank at distance v needs a
// residual threshold v - μ + 1 unless an infinite row is required.
inline D needed(D v,D mu){
    if(v==INF)return INF;
    return v<mu?0:v-mu+1;
}
struct Profile{
    vector<V> goals;
    vector<vector<D>> limit;
    vector<vector<D>> nearest;
    explicit Profile(const PortalMap& m,vector<V> dest)
       :goals(move(dest)),limit(goals.size(),vector<D>(m.cells.size())),
        nearest(goals.size(),vector<D>(m.cells.size())){
        check(!goals.empty()&&goals[0]>0&&is_sorted(goals.begin(),goals.end()),"bad coverage targets");
    }
    template<class Record>void quantile(const Slices& s,const List& row,Record record)const{
        V mass=0,level=0;
        for(auto u:row){
            mass+=s.weight[V(u)];
            while(level<goals.size()&&mass>=goals[level]){
                record(level,site_distance(u));++level;
            }
            if(level==goals.size())return;
        }
        while(level<goals.size()){record(level,INF);++level;}
    }
    void compute(Ranked& tab){
        double t=now();auto& s=tab.s;auto& m=s.m;List row;
        for(V b=1;b<m.cells.size();++b){
            auto& p=m.cells[b].port;
            for(auto v:p){
                quantile(s,tab.rows[v],[&](V j,D d){
                    nearest[j][b]=max(nearest[j][b],needed(d,0));
                });
            }
            for(V x:s.contact[b]){
                auto src=m.arm.data()+m.node[x].arm;
                D mu=*min_element(src,src+p.size());
                tab.query(x,row);
                quantile(s,row,[&](V j,D d){
                    limit[j][b]=max(limit[j][b],needed(d,mu));
                });
            }
            for(V j=0;j<goals.size();++j){
                if(limit[j][b]>nearest[j][b])throw logic_error("contact rank exceeds the port bound");
                if(j&&limit[j][b]<limit[j-1][b])throw logic_error("unordered radii");
            }
        }
        tab.log.contact_s=now()-t;
    }
};
struct Census{
    const PortalMap& m;
    vector<D> dist;vector<V> touched,stamp,roots;
    vector<Hit> heap;vector<D> first;
    U pops=0;
    explicit Census(const PortalMap& m)
       :m(m),dist(m.overlay.size(),INF),stamp(m.cells.size()){}
    // Return the sorted first distance at which each OTHER region occurs.
    // A rank bound admits every target in its last equality layer.
    void visit(V b,D stop){
        first.clear();if(!stop)return;
        auto push=[&](V v,D d){
            if(d>=stop||d>=dist[v])return;
            if(dist[v]==INF)touched.push_back(v);
            dist[v]=d;heap.emplace_back(d,v);push_heap(heap.begin(),heap.end(),greater<Hit>());
        };
        for(auto p:m.cells[b].port)push(p,0);
        while(!heap.empty()){
            pop_heap(heap.begin(),heap.end(),greater<Hit>());
            auto [d,v]=heap.back();heap.pop_back();if(dist[v]!=d)continue;
            ++pops;
            for(auto e:m.rev[v])if(e.cell!=b&&!stamp[e.cell]){
                stamp[e.cell]=1;roots.push_back(e.cell);first.push_back(d);
            }
            for(auto e:m.overlay[v])push(e.v,d+e.w);
        }
        for(V t:roots)stamp[t]=0;
        for(V t:touched)dist[t]=INF;
        touched.clear();roots.clear();
    }
    V take(D horizon)const{return V(lower_bound(first.begin(),first.end(),horizon)-first.begin());}
    vector<V> caps(const vector<D>& limit){
        check(limit.size()==m.cells.size(),"radius count");
        vector<V> a(limit.size());
        for(V b=1;b<limit.size();++b){visit(b,limit[b]);a[b]=V(first.size());}
        return a;
    }
};
// Calculate only the upper certificate needed for a serving index. Lower
// certificates are an optional diagnostic. The complete portal table and all
// group memberships are destroyed before any candidate answers are served.
struct Plan{
    vector<D> limit;
    vector<V> cap;
    Tally stats;
    U groups=0,exposed=0,sites=0;
    double slicing_s=0,graph_s=0,count_s=0,total_s=0;
    Plan(const Core& core,const PortalMap& map,V size,V h){
        double t=now();
        {
            Slices s(core,map,size);
            groups=s.part.size();exposed=s.exposed;sites=s.sites;
            slicing_s=now()-t;double a=now();
            SweepGraph g(relay::Network::hierarchy(map));
            graph_s=now()-a;
            Ranked board(s,g,h,true);Profile p(map,{h});p.compute(board);
            stats=board.log;limit=move(p.limit.front());
        }
        double t1=now();cap=Census(map).caps(limit);count_s=now()-t1;total_s=now()-t;
    }
};
} // namespace lab::volume
