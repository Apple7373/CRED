#pragma once
#include "portal.hpp"
namespace lab {
// Full-range, object-independent directory. Each upward hub has one
// occurrence per incident REGION. A region shares its normalized port
// vectors over all upper hubs with the same residuals.
struct FarMap{
    explicit FarMap(ArchiveLoad) {}
    struct Item{D base;V other,idx;
        bool operator<(Item b)const{return base!=b.base?base<b.base:other<b.other;}
    };
    struct Atom{V port;D w;};
    struct Plan{
        V count=0;
        vector<V> ends;
        vector<Atom> terms;
        D apply(V p,const D* arms)const{
            if(p<count)return arms[p];
            p-=count;D v=INF;
            for(V j=p?ends[p-1]:0;j<ends[p];j++){
                auto a=terms[j];v=min(v,a.w+arms[a.port]);
            }
            return v;
        }
    };
    vector<Plan> plans;
    vector<vector<Item>> out,in;
    uint64_t columns=0,dense=0,kept=0,patterns=0;
    explicit FarMap(const Hierarchy& h,const PortalMap& m){
        vector<V> aid(h.ord.size()+1),point{0};
        for(V x:h.ord)if(!m.node[x].depth){aid[x]=point.size();point.push_back(x);}
        check(point.size()==m.overlay.size(),"wrong far anchor count");
        vector<V> addr(point.size());
        size_t size=0;for(V i=1;i<point.size();i++)size+=h.depth[point[i]];
        PortalMap::limit(size);
        vector<D> dist(size,INF);size_t head=0;
        for(V i=point.size()-1;i>0;i--){
            V x=point[i],d=h.depth[x];addr[i]=head;D* row=dist.data()+head;
            head+=d;row[d-1]=0;
            for(auto [y,w,f]:h.up[x]){
                if(!aid[y])throw logic_error("upper region not closed");
                auto prev=dist.data()+addr[aid[y]];
                for(V j=0;j<h.depth[y];j++)row[j]=min(row[j],prev[j]+w);
            }
        }
        plans.resize(m.cells.size());out.resize(m.cells.size());in.resize(point.size());
        vector<V> offset(point.size(),UINT32_MAX),touched;
        vector<V> freq(point.size());
        vector<D> buf,profile;
        for(V z=1;z<m.cells.size();z++){
            auto& c=m.cells[z];auto& p=plans[z];V n=p.count=c.port.size();
            buf.clear();touched.clear();profile.resize(n);
            for(V i=0;i<n;i++){
                V a=c.port[i];
                for(V x=point[a];x;x=h.parent[x]){
                    V j=aid[x];
                    // Labels are restricted to monotone upward paths. An
                    // ancestor may have only saturated upward paths even
                    // though a finite route goes via a higher hub. No
                    // finite witness can use this leg. Allocate a column
                    // only when its first finite incident port is found.
                    D label=dist[addr[a]+h.depth[x]-1];
                    if(label>=INF)continue;
                    if(offset[j]==UINT32_MAX){
                        offset[j]=PortalMap::limit(buf.size());touched.push_back(j);
                        buf.resize(buf.size()+n,INF);
                    }
                    buf[offset[j]+i]=label;
                }
            }
            out[z].reserve(touched.size());columns+=touched.size();
            std::map<vector<D>,V> ids;
            for(V v:touched){
                auto* val=buf.data()+offset[v];offset[v]=UINT32_MAX;
                V idx=0,cnt=0;D base=INF;
                for(V i=0;i<n;i++)if(val[i]!=INF)base=min(base,val[i]);
                if(base==INF)throw logic_error("empty far column");
                // Remove only when another port can represent this distance
                // to the same hub for EVERY endpoint of the region.
                for(V i=0;i<n;i++){
                    profile[i]=INF;if(val[i]==INF)continue;
                    ++dense;bool drop=false;
                    for(V j=0;j<n;j++)if(val[j]<val[i] && val[j]+c.d(i,j)<=val[i]){
                        drop=true;break;
                    }
                    if(!drop){idx=i;++cnt;++kept;profile[i]=val[i]-base;}
                }
                if(!cnt)throw logic_error("all far arms dominated");
                if(cnt>1){
                    auto [it,ok]=ids.try_emplace(profile,n+p.ends.size());
                    if(ok){
                        ++patterns;
                        for(V i=0;i<n;i++)if(profile[i]<INF)p.terms.push_back({i,profile[i]});
                        p.ends.push_back(PortalMap::limit(p.terms.size()));
                    }
                    idx=it->second;
                }
                out[z].push_back({base,v,idx});++freq[v];
            }
            sort(out[z].begin(),out[z].end());
            p.terms.shrink_to_fit();p.ends.shrink_to_fit();
        }
        vector<D>().swap(dist);vector<V>().swap(aid);
        for(V i=1;i<in.size();i++)in[i].reserve(freq[i]);
        for(V z=1;z<out.size();z++)for(auto e:out[z])in[e.other].push_back({e.base,z,e.idx});
        for(auto& row:in)sort(row.begin(),row.end());
    }
    // Both directions work without writing object postings to any hub.
    // Probe occupied regions by scanning their hub labels when there are
    // few objects. Otherwise scan hub-to-region lists in increasing order.
    template<bool Track,class Index,class Offer,class Stats>
    void search(Index& idx,V b,D shift,const D* arm,D root,const D& top,Offer offer,Stats* s,bool direct)const{
        const auto& p=plans[b];
        auto& seen=idx.dist;
        if(direct){
            for(auto src:out[b]){
                if(uint64_t(root)+src.base>top)break;
                uint64_t d=uint64_t(shift)+src.base+p.apply(src.idx,arm);
                if(d>top||d>=INF)continue;
                seen[src.other]=D(d);idx.touched.push_back(src.other);
            }
            for(V target=1;target<idx.head.size();target++)if(target!=b&&idx.head[target]){
                const auto& plan=plans[target];
                for(V z=idx.head[target];z;z=idx.members[z].next){
                    auto& o=idx.members[z];D best=INF;
                    for(auto v:out[target]){
                        if(uint64_t(v.base)+o.offset>min(best,top))break;
                        if constexpr(Track)++s->settled;
                        D a=seen[v.other];
                        uint64_t d=uint64_t(a)+v.base+o.offset;
                        if(d>top||d>=best)continue;
                        if constexpr(Track)++s->read;
                        best=min<uint64_t>(best,d+plan.apply(v.idx,o.arm));
                    }
                    if(best<INF)offer(o,best,true);
                }
            }
            for(V h:idx.touched)seen[h]=INF;
            idx.touched.clear();return;
        }
        for(auto src:out[b]){
            if(uint64_t(root)+src.base>top)break;
            uint64_t d=uint64_t(shift)+src.base+p.apply(src.idx,arm);if(d>top||d>=INF)continue;
            for(auto e:in[src.other]){
                uint64_t l=d+e.base;if(l>top)break;
                if constexpr(Track)++s->settled;
                if(e.other==b)continue;
                for(V z=idx.head[e.other];z;z=idx.members[z].next){
                    auto& o=idx.members[z];uint64_t w=l+o.offset;
                    if(w>top)continue;
                    if(o.pos<idx.heap.size()&&V(idx.heap[o.pos])==o.id&&w>=(idx.heap[o.pos]>>32))continue;
                    if constexpr(Track)++s->read;
                    offer(o,w+plans[e.other].apply(e.idx,o.arm),false);
                }
            }
        }
    }
    size_t bytes()const{
        size_t v=sizeof(*this)+plans.capacity()*sizeof(Plan)+(out.capacity()+in.capacity())*sizeof(vector<Item>);
        for(auto& p:plans)v+=p.terms.capacity()*sizeof(Atom)+p.ends.capacity()*sizeof(V);
        for(auto& w:out)v+=w.capacity()*sizeof(Item);
        for(auto& w:in)v+=w.capacity()*sizeof(Item);return v;
    }
};
} // namespace lab
