#pragma once
#include "hierarchy.hpp"
#ifdef LAB_OWNERS
#include "ownership.hpp"
#endif
namespace lab {
// Static geometry shared by an arbitrary number of independently updated
// object sets. Regions partition the vertices, but their port sets may
// overlap. Each region contains at most one unmaterialized subtree.
struct PortalMap {
    explicit PortalMap(ArchiveLoad) {}
    struct Node { V cell=0,arm=0,local=0,depth=0; };
    struct Cell {
        vector<V> port;
        vector<D> metric;
        V size=0;
#ifdef LAB_LINEAGE
        V trace=0; // per string in units of 32 bits, zero means ordinary separate rows
#endif
        D d(V i,V j)const{return metric[size_t(i)*port.size()+j];}
    };
    struct Incidence { V cell,pos; };
    vector<Node> node;
    vector<Cell> cells;
    vector<V> parent;
    vector<vector<Incidence>> rev;
    Graph overlay;
    vector<D> arm,local;
    size_t contacts=0,edges_before=0,edges=0,extra=0,maxdeg=0;
    static V limit(size_t n){if(n>=UINT32_MAX)throw overflow_error("region offset");return V(n);}
#ifdef LAB_OWNERS
    explicit PortalMap(const Hierarchy& t,const Graph& g,V threshold,bool thin=true,const OwnershipCut* cut=nullptr){
#else
    explicit PortalMap(const Hierarchy& t,const Graph& g,V threshold,bool thin=true){
#endif
        check(threshold>0&&g.size()==t.ord.size()+1,"bad portal geometry");
        V n=t.ord.size();node.resize(n+1);parent=t.parent;
        vector<V> mass(n+1,1),index(n+1),vertex{0};
#ifdef LAB_OWNERS
        check(!cut||(cut->rep&&cut->rep->size()==n+1&&cut->upper.size()==n+1),"invalid ownership plan");
#endif
        for(V x:t.ord){
            if(V p=parent[x])mass[p]+=mass[x];
#ifdef LAB_OWNERS
            if(cut?bool(cut->upper[x]):mass[x]>=threshold){index[x]=vertex.size();vertex.push_back(x);}
#else
            if(mass[x]>=threshold){index[x]=vertex.size();vertex.push_back(x);}
#endif
        }
        cells.emplace_back();
        for(auto it=t.ord.rbegin();it!=t.ord.rend();++it)if(!index[*it]){
            V x=*it,p=parent[x];
            auto& r=node[x];
            if(!p || index[p]){
                r.cell=cells.size();r.depth=1;auto& z=cells.emplace_back();
                for(auto [a,d,l]:t.up[x]){
                    if(!index[a])throw logic_error("bad cell boundary");
                    z.port.push_back(index[a]);
                }
            }else{r.cell=node[p].cell;r.depth=node[p].depth+1;}
            ++cells[r.cell].size;
        }
        vector<V>().swap(mass);
        // Every segment between consecutive anchors either is an edge in
        // the core or travels through one small tree. Such a portal pair
        // occurs in the completed graph. Its chord weight is a real walk
        // no longer than the segment. Hence this sparse graph is isometric
        // on anchors, even when a chord uses a third anchor internally.
        overlay.resize(vertex.size());
        {
            vector<vector<V>> need(vertex.size());
            for(V a=1;a<vertex.size();a++)
                for(auto e:g[vertex[a]])if(a<index[e.v])need[a].push_back(index[e.v]);
            for(auto& c:cells)for(size_t i=0;i<c.port.size();i++)
                for(size_t j=i+1;j<c.port.size();j++){
                    V a=c.port[i],b=c.port[j];if(a>b)swap(a,b);
                    need[a].push_back(b);
                }
            for(V a=1;a<vertex.size();a++){
                auto& v=need[a];sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
                auto& up=t.up[vertex[a]];size_t j=0;
                for(V b:v){
                    while(j<up.size() && index[up[j].v]<b)++j;
                    if(j==up.size() || index[up[j].v]!=b || !up[j].w)
                        throw logic_error("missing portal chord");
                    // A restricted valley may be longer than INF even
                    // when a path through a higher anchor is very short.
                    // Every segment of a representable shortest path has
                    // a finite chord, so a saturated chord can be omitted.
                    if(up[j].w>=INF)continue;
                    D w=up[j].w;overlay[a].push_back({b,w});overlay[b].push_back({a,w});++edges_before;
                }
            }
        }
        edges=edges_before;
        if(thin){
            vector<D> d(vertex.size(),INF);
            vector<vector<char>> keep(vertex.size());
            for(V a=1;a<vertex.size();a++){
                auto& u=overlay[a];for(auto e:u)d[e.v]=e.w;
                for(auto e:u){
                    bool remove=false;
                    for(auto w:overlay[e.v])if(w.w+d[w.v]<=e.w){remove=true;break;}
                    keep[a].push_back(!remove);
                }
                for(auto e:u)d[e.v]=INF;
            }
            size_t total=0;
            for(V a=1;a<vertex.size();a++){
                auto& u=overlay[a];size_t j=0;
                for(size_t i=0;i<u.size();i++)if(keep[a][i])u[j++]=u[i];
                u.resize(j);u.shrink_to_fit();total+=j;
            }
            if(total%2)throw logic_error("asymmetric reduced overlay");
            edges=total/2;
        }
        // Give every anchor one owner. Prefer a region where it is a
        // necessary boundary. If not, attach it to the nearest such owner.
        vector<V> own(vertex.size());vector<D> d(vertex.size(),INF);
        priority_queue<Hit,vector<Hit>,greater<Hit>> pq;
#ifdef LAB_OWNERS
        if(cut){
            for(V v=1;v<vertex.size();++v){
                V x=vertex[v],r=cut->rep->at(x),b=node.at(r).cell;
                check(r&&b&&node[r].depth,"anchor representative outside all cells");
                auto& a=cells[b];
                if(find(a.port.begin(),a.port.end(),v)==a.port.end()){
                    a.port.push_back(v);++extra;
                }
                node[x].cell=b;++a.size;
            }
        }else{
#endif
        for(V z=1;z<cells.size();z++)for(V v:cells[z].port){
            if(!own[v] || cells[z].size<cells[own[v]].size)own[v]=z;
        }
        for(V v=1;v<vertex.size();v++)if(own[v]){d[v]=0;pq.emplace(0,v);}
        while(!pq.empty()){
            auto [x,v]=pq.top();pq.pop();if(d[v]!=x)continue;
            for(auto [u,w]:overlay[v])if(x+w<d[u]){
                d[u]=x+w;own[u]=own[v];pq.emplace(d[u],u);
            }
        }
        for(V v=1;v<vertex.size();v++){
            if(!own[v] || (d[v] && cells[own[v]].port.size()>=24)){
                own[v]=cells.size();cells.emplace_back();
            }
            if(d[v]){cells[own[v]].port.push_back(v);++extra;}
            node[vertex[v]].cell=own[v];++cells[own[v]].size;
        }
#ifdef LAB_OWNERS
        }
#endif
        rev.resize(vertex.size());
        for(V z=1;z<cells.size();z++){
            auto& c=cells[z];size_t h=c.port.size();
            if(h>UINT16_MAX)throw overflow_error("port id overflow");
            maxdeg=max(maxdeg,h);contacts+=h;c.metric.assign(h*h,INF);
            for(V j=0;j<h;j++)rev[c.port[j]].push_back({z,j});
        }
        // Compute exact distances on each small extended boundary, using a
        // single truncated search per source, shared across all its cells.
        fill(d.begin(),d.end(),INF);
        vector<V> touched;vector<char> wanted(vertex.size());
        for(V v=1;v<vertex.size();v++){
            V missing=0;
            for(auto [b,i]:rev[v])for(V u:cells[b].port)if(!wanted[u]){wanted[u]=1;++missing;}
            d[v]=0;touched.push_back(v);pq.emplace(0,v);
            while(missing && !pq.empty()){
                auto [x,u]=pq.top();pq.pop();if(d[u]!=x)continue;
                if(wanted[u]){wanted[u]=0;if(!--missing)break;}
                for(auto [p,w]:overlay[u])if(x+w<d[p]){
                    if(d[p]==INF)touched.push_back(p);
                    d[p]=x+w;pq.emplace(d[p],p);
                }
            }
            if(missing)throw logic_error("disconnected portal set");
            for(auto [b,i]:rev[v]){
                auto& c=cells[b];
                for(size_t j=0;j<c.port.size();j++)c.metric[i*c.port.size()+j]=d[c.port[j]];
            }
            while(!pq.empty())pq.pop();
            for(V p:touched)d[p]=INF;touched.clear();
        }
        size_t inn=0,arms=0;
        for(V x:t.ord){
            auto& r=node[x];r.arm=limit(arms);r.local=limit(inn);
            inn+=r.depth;arms+=cells[r.cell].port.size();
        }
        limit(inn);limit(arms);local.assign(inn,INF);arm.assign(arms,INF);
        // Place global arms alongside local restricted rows. An upper
        // neighbour that belongs to a different region uses this region's
        // exact port metric, never the other region's local vector.
        for(auto it=t.ord.rbegin();it!=t.ord.rend();++it){
            V x=*it;auto& r=node[x];auto& c=cells[r.cell];V h=c.port.size();
            auto anchor_row=[&](V u)->const D*{
                auto a=find(c.port.begin(),c.port.end(),index[u]);
                if(a==c.port.end())throw logic_error("uncovered exit");
                return c.metric.data()+h*(a-c.port.begin());
            };
            if(!r.depth){copy_n(anchor_row(x),h,arm.data()+r.arm);continue;}
            local[r.local+r.depth-1]=0;
            for(auto [v,w,p]:t.up[x]){
                auto& s=node[v];
                if(s.depth){
                    if(r.cell!=s.cell)throw logic_error("low arc leaves region");
                    for(V j=0;j<s.depth;j++)local[r.local+j]=min(local[r.local+j],w+local[s.local+j]);
                }
                if(h){
                    auto src=s.depth?arm.data()+s.arm:anchor_row(v);
                    for(V j=0;j<h;j++)arm[r.arm+j]=min(arm[r.arm+j],w+src[j]);
                }
            }
            for(V j=0;j<h;j++)if(arm[r.arm+j]>=INF)throw overflow_error("missing global arm");
        }
    }
    D same(V x,V y)const{
        auto& a=node[x];auto& b=node[y];auto& c=cells[a.cell];
        if(a.cell!=b.cell)throw logic_error("incompatible cells");
        D d=INF;
        if(a.depth&&b.depth){
            while(node[x].depth>node[y].depth)x=parent[x];
            while(node[y].depth>node[x].depth)y=parent[y];
            while(x!=y){x=parent[x];y=parent[y];}
            for(V j=0;j<node[x].depth;j++)d=min(d,local[a.local+j]+local[b.local+j]);
        }
        for(V j=0;j<c.port.size();j++)d=min(d,arm[a.arm+j]+arm[b.arm+j]);
        return d;
    }
    size_t bytes()const{
        size_t n=sizeof(*this)+node.capacity()*sizeof(Node)+(arm.capacity()+local.capacity()+parent.capacity())*4;
        n+=cells.capacity()*sizeof(Cell)+overlay.capacity()*sizeof(vector<Edge>)+rev.capacity()*sizeof(vector<Incidence>);
        for(auto& c:cells)n+=(c.port.capacity()+c.metric.capacity())*4;
        for(auto& v:overlay)n+=v.capacity()*sizeof(Edge);
        for(auto& v:rev)n+=v.capacity()*sizeof(Incidence);
        return n;
    }
};
} // namespace lab
