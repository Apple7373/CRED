#pragma once
#include "layout.hpp"
#include "small_sort.hpp"
namespace lab {
// Preorder RMQ gives the common-prefix length for all resolutions.
// A finer low subtree is a suffix of the coarse one. This data is static.
struct CommonAncestors{
    vector<V> id;vector<vector<uint16_t>> table;
    explicit CommonAncestors(const PortalMap& p):id(p.node.size()){
#ifdef LAB_LINEAGE
        if(p.cells[0].trace&&p.cells[0].trace!=UINT32_MAX){vector<V>().swap(id);return;}
#endif
        const V n=id.size()-1;
        vector<vector<V>> children(n+1);
        for(V x=1;x<=n;x++)if(p.node[x].depth)
            children[p.node[x].depth==1?0:p.parent[x]].push_back(x);
        vector<V> pending=move(children[0]);vector<uint16_t> depth;
        size_t largest=1;
        for(auto& z:p.cells)largest=max<size_t>(largest,z.size);
        while(!pending.empty()){
            V x=pending.back();pending.pop_back();
            if(p.node[x].depth>UINT16_MAX)throw overflow_error("local tree depth");
            id[x]=depth.size();depth.push_back(p.node[x].depth-1);
            for(V u:children[x])pending.push_back(u);
        }
        table.emplace_back(move(depth));
        for(V w=2;w<=largest;w*=2){
            auto prior=table.size()-1;
            if(table.front().size()<w)break;
            auto& v=table.emplace_back(table.front().size()-w+1);
            auto& a=table[prior];
            for(V j=0;j<v.size();j++)v[j]=min(a[j],a[j+w/2]);
        }
    }
    // Distinct interior vertices in one local component.
    V shared(V x,V y)const{
        V a=id[x],b=id[y];
        if(a>b)swap(a,b);
        V len=b-a;
        if(!len)throw logic_error("identical RMQ positions");
        auto k=bit_width(len)-1;auto& z=table[k];
        return min(z[a+1],z[b+1-(1u<<k)]);
    }
    size_t bytes()const{
        size_t n=sizeof(*this)+id.capacity()*sizeof(V)+table.capacity()*sizeof(table[0]);
        for(auto& x:table)n+=2*x.capacity();
        return n;
    }
};

struct BucketIndex{
    struct Member{V id,x;D shift;const D* arm;};
    struct Cell{
        Member one{};
        vector<Member> more;
        vector<D> compact;
    };
    static constexpr V dirty=UINT32_MAX;
    struct Tier{
        vector<V> status;
        vector<Cell> cells;
        void make(size_t n){status.assign(n,dirty);cells.resize(n);}
    };
    struct Log{
        size_t queries=0,reads=0,rebuilds=0,copied=0,live=0,local=0,terms=0,nonempty=0,tries=0,retries=0,rank=0;
        double scanned=0;
    } count;
    const Core& c;
    const LiftMaps& s;
    const CommonAncestors* lca;
    LiftIndex base;
    vector<array<V,4>> target;
    array<Tier,4> cache;
    vector<V> enabled;
    vector<uint64_t> list;
    V copy_width;
    unsigned select=0;
    size_t posts=0;
    BucketIndex(const Core& c,const LiftMaps& m,const vector<V>& objects,const CommonAncestors* lca=nullptr,V limit=0)
      :c(c),s(m),lca(lca),base(c,m,objects),target(base.atoms()),copy_width(limit),posts(objects.size()){
        for(auto& r:s.refs)check(!r->symbolic_bytes&&!r->guarded,"cache requires dense real columns");
        for(V x=1;x<m.maps.front()->node.size();x++){
            auto& a=target[base.atomic_cell(x)];
            for(V j=0;j<s.maps.size();j++)a[j]=s.maps[j]->node[x].cell;
        }
    }
    size_t bytes()const{
        size_t b=sizeof(*this)-sizeof(base)+base.bytes()+(lca?lca->bytes():0)+target.capacity()*sizeof(target[0])+
                 list.capacity()*8+enabled.capacity()*4;
        for(auto& a:cache){
            b+=a.cells.capacity()*sizeof(Cell)+a.status.capacity()*4;
            for(auto& e:a.cells)b+=e.more.capacity()*sizeof(Member)+e.compact.capacity()*4;
        }
        return b;
    }
    void change(char op,V v){
        base.change(op,v);posts=base.posts;
        auto& dest=target[base.atomic_cell(c.id[v])];
        for(V j:enabled)cache[j].status[dest[j]]=dirty;
    }
    V choose(V k)const{return base.choose(k);}
    void init(V j){
        if(cache.at(j).status.empty()){
            cache[j].make(s.maps.at(j)->cells.size());
            enabled.push_back(j);
        }
    }
    template<bool Track>V fill(V j,V b){
        auto& m=*s.maps[j];auto& t=cache[j];auto& u=t.cells[b];V n=0;
        u.more.clear();
        base.visit_members(j,b,[&](auto& p){
            auto& r=m.node[p.x];
            Member z{p.id,p.x,p.shift,m.arm.empty()?nullptr:m.arm.data()+r.arm};
            if(n)u.more.push_back(z);else u.one=z;
            ++n;
        });
        if constexpr(Track)++count.rebuilds;
        if(n&&copy_width&&!m.cells[b].port.empty()){
            V x=u.one.x;
            V width=(x+1<m.node.size()?m.node[x+1].arm:V(m.arm.size()))-m.node[x].arm;
            if(width&&width<=copy_width){
                if constexpr(Track)count.copied+=size_t(n)*width;
                u.compact.resize(size_t(n)*width);
                auto p=u.compact.data();
                auto store=[&](Member& z){copy_n(z.arm,width,p);z.arm=p;p+=width;};
                store(u.one);
                for(auto& a:u.more)store(a);
            }
        }
        return t.status[b]=n;
    }
    void warm(V j){
        init(j);
        for(V b=1;b<cache[j].cells.size();b++)if(cache[j].status[b]==dirty)fill<false>(j,b);
    }
    D tree(V x,V y)const{
        D both=c.offset[x]+c.offset[y];
        while(x!=y){if(c.offset[x]>c.offset[y])x=c.par[x];else y=c.par[y];}
        return both-2*c.offset[x];
    }
    template<bool UseRMQ>D local(V j,V x,const D* u,const Member& z)const{
        auto& m=*s.maps[j];auto& p=*s.maps[0];V y=z.x;
        if constexpr(!UseRMQ)return s.same(j,x,y,u,z.arm);
        auto& a=m.node[x];auto& b=m.node[y];
        D best=INF;
        if(a.depth&&b.depth){
            V lost=p.node[x].depth-a.depth;
            V common=lca->shared(x,y);
            if(common<=lost)throw logic_error("no common ancestor inside cell");
            auto l=p.local.data()+a.local;auto r=p.local.data()+b.local;
            for(V q=0;q<common-lost;q++)best=min(best,l[q]+r[q]);
        }
        for(V v=0;v<m.cells[a.cell].port.size();v++)best=min(best,u[v]+z.arm[v]);
        return best;
    }
    template<bool Track=false>Answer ask(V q,V k,V force=UINT32_MAX){
        if(lca)return lookup<Track,true>(q,k,force);
        return lookup<Track,false>(q,k,force);
    }
    template<bool Track,bool UseRMQ>Answer lookup(V q,V k,V force){
        if(!q||q>=c.id.size()||!k)throw invalid_argument("invalid top-k query");
        if constexpr(Track)++count.queries;
        V j=force==UINT32_MAX?base.choose(k):force;
        init(j);
        auto& m=*s.maps[j];auto& layer=cache[j];
        V x=c.id[q],shift=c.offset[q];
        auto node=m.node[x];V b=node.cell;
        auto& home=m.cells[b];auto& row=s.rows[j]->rows[b];
        auto arm=home.port.empty()?nullptr:m.arm.data()+node.arm;
        list.clear();D upper=INF;
        bool net=(select&1)&&k<=64,early=select&2,done=false;
        uint64_t at=2ull*k;
        if((select&4)&&k<=64)at=bit_ceil((5u*k+3)/4);
        auto clip=[&](){
            if(net){
                if(!done)sort_packed(list);
                done=true;list.resize(k);upper=list.back()>>32;
                return;
            }
            nth_element(list.begin(),list.begin()+k-1,list.end());
            list.resize(k);upper=list.back()>>32;
        };
        auto offer=[&](const Member& z,uint64_t d){
            if(d>upper||d>=INF)return;
            list.push_back((d<<32)|z.id);
            done=false;
            if(early&&list.size()==k)upper=*max_element(list.begin(),list.end())>>32;
            if(list.size()>=at)clip();
        };
        auto visit=[&](V a,auto consume){
            if constexpr(Track)++count.reads;
            V n=layer.status[a];
            if(n==dirty)n=fill<Track>(j,a);
            if(!n)return;
            if constexpr(Track){++count.nonempty;count.live+=n;}
            auto& cell=layer.cells[a];consume(cell.one);
            if(n>1)for(auto& z:cell.more)consume(z);
        };
        visit(b,[&](const Member& z){
            if constexpr(Track)++count.local;
            offer(z,z.x==x?tree(q,z.id):uint64_t(shift)+local<UseRMQ>(j,x,arm,z)+z.shift);
        });
        if(arm){
            uint64_t root=uint64_t(shift)+*min_element(arm,arm+home.port.size());
            V begin=0;
            for(auto e:row.targets){
                if(root+e.floor>upper)break;
                visit(e.cell,[&](const Member& z){
                    if(root+e.floor+z.shift>upper)return;
                    if constexpr(Track)count.terms+=e.end-begin;
                    uint64_t d=INF;
                    for(V r=begin;r<e.end;r++){
                        auto p=row.pairs[r];
                        d=min(d,uint64_t(p.d)+arm[p.a]+z.arm[p.b]);
                    }
                    offer(z,d+shift+z.shift);
                });
                begin=e.end;
            }
            if(row.stop<INF&&upper>=root+row.stop){
                if(list.size()>=k)clip();
                if(upper>=root+row.stop){
                    if constexpr(Track)++count.retries;
                    return base.ask(q,k,nullptr,j?j-1:0);
                }
            }
        }
        if(net){
            if(!done)sort_packed(list);
            if(list.size()>k)list.resize(k);
        }else{
            if(list.size()>k){nth_element(list.begin(),list.begin()+k,list.end());list.resize(k);}
            sort(list.begin(),list.end());
        }
        Answer out;out.reserve(list.size());
        for(auto v:list)out.emplace_back(v>>32,V(v));
        return out;
    }
};
} // namespace lab
