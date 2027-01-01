#pragma once
#include "levels.hpp"
#include "floor.hpp"
namespace lab {
// All cuts use the same elimination order and increasing upper sets.
// A first fine anchor on a shortest path to any coarse port belongs
// either to the coarse cell or to that cell's port set. Region owners
// themselves need NOT be nested. Store a rectangle per intersecting pair.
struct Lift {
    struct Rect {V start,end,width;size_t costs;};
    vector<Rect> rect;
    vector<V> input;
    vector<D> weight;
    size_t total=0,valid=0,verified=0;
    size_t bytes()const{return sizeof(*this)+rect.capacity()*sizeof(Rect)+4*(input.capacity()+weight.capacity());}
    static void minimize(V n,const D* a,D d,D* dest,bool first){
        if(first)for(V i=0;i<n;i++)dest[i]=a[i]+d;
        else for(V i=0;i<n;i++)dest[i]=min(dest[i],a[i]+d);
    }
    void eval(V id,const D* raw,D* dest)const{
        auto& t=rect[id];const D* p=weight.data()+t.costs;
        for(V j=t.start;j<t.end;j++,p+=t.width)minimize(t.width,p,raw[input[j]],dest,j==t.start);
    }
    void build(const Hierarchy& h,PortalMap& coarse,const PortalMap& fine,Factor& columns,
               bool stages,bool audit){
        const auto n=coarse.node.size();
        vector<V> high{0},index(n),owner(n),next(n),head(fine.cells.size());
        V id=0;
        for(V x:h.ord){
            if(!fine.node[x].depth)high.push_back(x);
            if(!coarse.node[x].depth)index[x]=++id;
            V f=fine.node[x].cell;next[x]=head[f];head[f]=x;
        }
        if(high.size()!=fine.overlay.size()||id+1!=coarse.overlay.size())throw logic_error("anchor enumeration mismatch");
        vector<D> work,want,out;
        for(V f=1;f<fine.cells.size();f++){
            auto& src=fine.cells[f];std::map<V,V> cached;
            for(V x=head[f];x;x=next[x]){
                V c=coarse.node[x].cell;auto& dst=coarse.cells[c];V count=dst.port.size();
                auto [it,fresh]=cached.try_emplace(c,PortalMap::limit(rect.size()));
                owner[x]=it->second;
                if(fresh){
                    auto& piece=rect.emplace_back();
                    piece.width=count+(stages?0:columns.book[c].ends.size());
                    piece.start=PortalMap::limit(input.size());piece.costs=weight.size();
                    total+=src.port.size();
                    vector<pair<V,const D*>> origins;
                    for(V p=0;p<src.port.size()&&count;p++){
                        V u=high[src.port[p]];auto& node=coarse.node[u];
                        if(node.cell==c)origins.emplace_back(p,coarse.arm.data()+node.arm);
                        else if(index[u]){
                            auto z=find(dst.port.begin(),dst.port.end(),index[u]);
                            if(z!=dst.port.end())origins.emplace_back(p,dst.metric.data()+size_t(z-dst.port.begin())*count);
                        }
                    }
                    valid+=origins.size();
                    // If every raw direction can exit via another row at
                    // equal cost, this row contributes to NO composite.
                    for(auto [p,a]:origins){
                        bool use=false;
                        for(V j=0;j<count;j++){
                            bool via=false;
                            for(auto [q,b]:origins)if(q!=p&&src.d(p,q)+b[j]<=a[j]){via=true;break;}
                            if(!via){use=true;break;}
                        }
                        if(!use)continue;
                        input.push_back(p);
                        auto row=stages?a:columns.expand(c,a,work);
                        weight.insert(weight.end(),row,row+piece.width);
                    }
                    piece.end=PortalMap::limit(input.size());
                    if(count&&piece.start==piece.end)throw logic_error("empty lift");
                }
                if(audit&&count){
                    auto& piece=rect.at(owner[x]);
                    out.resize(piece.width);
                    eval(owner[x],fine.arm.data()+fine.node[x].arm,out.data());
                    auto reference=coarse.arm.data()+coarse.node[x].arm;
                    if(!equal(out.begin(),out.begin()+count,reference))throw logic_error("raw lift mismatch");
                    if(stages){
                        out.resize(count+columns.book[c].ends.size());
                        columns.book[c].extend(out.data(),out.data()+count);
                    }
                    auto desired=columns.expand(c,reference,want);
                    if(!equal(out.begin(),out.end(),desired))throw logic_error("composite lift mismatch");
                    verified+=out.size();
                }
            }
        }
        for(V x=1;x<n;x++)coarse.node[x].arm=owner[x];
        vector<D>().swap(coarse.arm);
        if(!stages){
            vector<Factor::Plan>().swap(columns.book);columns.symbolic_bytes=0;
        }
        rect.shrink_to_fit();input.shrink_to_fit();weight.shrink_to_fit();
    }
};

struct LiftMaps {
    explicit LiftMaps(ArchiveLoad) {}
    using Setting=pair<V,V>;
    vector<unique_ptr<PortalMap>> maps;
    vector<unique_ptr<Factor>> rows;
    vector<const Factor*> refs;
    vector<Lift> lift;
    Floors bounds;
    unique_ptr<FarMap> far;
    size_t original=0,raw=0,removed_local=0;
    double project=0;
    explicit LiftMaps(const Hierarchy& h,const Graph& g,const vector<Setting>& settings,string mode,
#ifdef LAB_OWNERS
                      bool audit=true,V workers=1,bool tighten=false,const vector<OwnershipCut>* cuts=nullptr){
        check(!cuts||cuts->size()==settings.size(),"cut cardinality mismatch");
#elif defined(LAB_RELAY)
                      bool audit=true,V workers=1,bool tighten=false,V relay_width=UINT32_MAX){
#else
                      bool audit=true,V workers=1,bool tighten=false){
#endif
        check(!settings.empty()&&settings.size()<=4,"one to four levels required");
        bool direct=mode=="lift",stages=mode=="staged",lazy=mode=="lazy";
        bool coarse=mode=="mixed";
        check(direct||stages||lazy||coarse||mode=="dense","invalid lift method");
        lift.resize(settings.size());
        for(size_t i=0;i<settings.size();i++){
            auto [s,cap]=settings[i];
            if(i&&s>settings[i-1].first)throw logic_error("wrong scale order");
#ifdef LAB_OWNERS
            auto& p=maps.emplace_back(make_unique<PortalMap>(h,g,s,true,cuts?&cuts->at(i):nullptr));
#else
            auto& p=maps.emplace_back(make_unique<PortalMap>(h,g,s));
#endif
            if(!far)far=make_unique<FarMap>(h,*p);
            raw+=p->arm.size();
            bool deferred=lazy||((direct||stages||coarse)&&i+1<settings.size());
#if defined(LAB_RELAY) && !defined(LAB_OWNERS)
            auto method=s>=relay_width?relay::Policy::ball:relay::Policy::heap;
            auto& t=rows.emplace_back(make_unique<Factor>(*p,cap,workers,deferred,false,method));
#else
            auto& t=rows.emplace_back(make_unique<Factor>(*p,cap,workers,deferred));
#endif
            if(tighten)bounds.apply(*t,g);
            original+=t->words;refs.push_back(t.get());
        }
        double start=now();
        if(direct||stages)for(V j=0;j+1<rows.size();j++)lift[j].build(h,*maps[j],*maps.back(),*rows[j],stages,audit);
        auto& base=*maps[0];
        for(V i=0;i<maps.size();i++){
            auto& m=*maps[i];
            if(i){
                for(V x:h.ord){
                    auto& v=m.node[x];auto& b=base.node[x];
                    if(v.depth>b.depth)throw logic_error("finer low depth increased");
                    V start=b.local+(b.depth-v.depth);
                    if(audit)for(V j=0;j<v.depth;j++)
                        if(m.local[v.local+j]!=base.local[start+j])throw logic_error("local suffix mismatch");
                    v.local=start;
                }
                removed_local+=m.local.size();
                vector<D>().swap(m.local);vector<V>().swap(m.parent);
            }
            // Levels always have a full-range FarMap. All of these arrays
            // are construction-only; do not charge them to any serving mode.
            for(auto& c:m.cells)vector<D>().swap(c.metric);
            Graph().swap(m.overlay);
            vector<vector<PortalMap::Incidence>>().swap(m.rev);
        }
        project=now()-start;
    }
    size_t extra()const{
        size_t b=sizeof(*this);
        for(auto& t:lift)b+=t.bytes();
        return b+maps.capacity()*sizeof(maps[0])+rows.capacity()*sizeof(rows[0])+refs.capacity()*sizeof(refs[0]);
    }
    const D* expand(V i,V x,vector<D>& tmp)const{
        auto& m=*maps[i];auto& v=m.node[x];auto& t=*rows[i];V count=m.cells[v.cell].port.size();
        if(!count)return nullptr;
        if(!lift[i].rect.empty()){
            auto& fine=*maps.back();auto& a=lift[i];
            tmp.resize(a.rect[v.arm].width+(t.book.empty()?0:t.book[v.cell].ends.size()));
            a.eval(v.arm,fine.arm.data()+fine.node[x].arm,tmp.data());
            if(!t.book.empty())t.book[v.cell].extend(tmp.data(),tmp.data()+count);
            return tmp.data();
        }
        auto src=m.arm.data()+v.arm;
        return t.symbolic_bytes?t.expand(v.cell,src,tmp):src;
    }
    D same(V i,V x,V y,const D* u,const D* v)const{
        auto& m=*maps[i];auto& common=*maps[0];auto& a=m.node[x];auto& b=m.node[y];
        D d=INF;
        if(a.depth&&b.depth){
            while(m.node[x].depth>m.node[y].depth)x=common.parent[x];
            while(m.node[y].depth>m.node[x].depth)y=common.parent[y];
            while(x!=y){x=common.parent[x];y=common.parent[y];}
            for(V j=0;j<m.node[x].depth;j++)d=min(d,common.local[a.local+j]+common.local[b.local+j]);
        }
        for(V j=0;j<m.cells[a.cell].port.size();j++)d=min(d,u[j]+v[j]);
        return d;
    }
};
struct LiftIndex:private Levels{
    const LiftMaps& store;
    struct Entry{V x=0,layer=0;vector<D> row;};
    vector<Entry> cache;
    vector<D> scratch;
    size_t misses=0,posts=0;
    bool early=false;
    using Levels::Stats;
    using Levels::choose;
    // Read-only structure with a visit API that accepts a generic callback.
    // The regional cache owns no list links. It reads only members of the
    // common refinement and is invalidated on every state transition.
    template<class Visitor>void visit_members(V level,V cell,Visitor fn){sets.visit(level,cell,fn);}
    V atomic_cell(V x)const{return sets.atom[x];}
    size_t atoms()const{return sets.head.size();}
    explicit LiftIndex(const Core& c,const LiftMaps& s,const vector<V>& init,bool clip=false):
        Levels(c,s.refs,*s.far,init,true),store(s),cache(sets.items.size()),posts(sets.live),early(clip){}
    void change(char op,V x){
        Levels::change(op,x);posts=sets.live;
        if(sets.items.size()>cache.size())cache.emplace_back();
    }
    const D* query(V i,V x){return store.expand(i,x,scratch);}
    const D* member(V i,Member& o,V pos){
        auto& m=*store.maps[i];
        if(store.lift[i].rect.empty()&&!store.rows[i]->symbolic_bytes)
            return m.arm.empty()?nullptr:m.arm.data()+m.node[o.x].arm;
        auto& e=cache[pos];
        if(e.x==o.x&&e.layer==i)return e.row.data();
        e.x=o.x;e.layer=i;++misses;
        auto p=store.expand(i,o.x,e.row);
        if(p&&p!=e.row.data()){
            auto n=m.cells[m.node[o.x].cell].port.size();e.row.assign(p,p+n);
        }
        return e.row.data();
    }
    D same(V i,V a,V b,const D* u,const D* v)const{return store.same(i,a,b,u,v);}
    template<bool Track=false> Answer ask(V q,V k,Stats* stats=nullptr,V force=UINT32_MAX){
        if(early)return lookup<Track,LiftIndex,true>(q,k,stats,force,this);
        return lookup<Track,LiftIndex>(q,k,stats,force,this);
    }
    size_t bytes()const{
        size_t b=Levels::bytes()+store.extra()+sizeof(LiftIndex)-sizeof(Levels)+cache.capacity()*sizeof(Entry)+scratch.capacity()*4;
        for(auto& z:cache)b+=z.row.capacity()*4;
        return b;
    }
};
} // namespace lab
