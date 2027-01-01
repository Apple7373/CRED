#pragma once
#ifndef LAB_LINEAGE
#error Define LAB_LINEAGE when compiling self-contained low-tree rows
#endif
#include "packed_tier.hpp"
namespace lab::lineage {
enum class Method:V{separate,fused,fixed,minimax};
inline const string names[]={"separate","fused","fixed","minimax"};
struct Stats{
    U vertices=0,cells=0,low=0,depth=0,steps=0,bits=0,words=0,wide=0;
    U extra=0,local=0,raw=0,peak=0,avoid=0,paths=0;
    double encode_s=0,write_s=0;
};
// A forest is compiled cell by cell. Actual nodes retain their original
// depths. Interior nodes of a prefix tree carry no geometric labels.
struct Codes{
    static constexpr V missing=UINT32_MAX;
    struct Branch{V left=missing,right=missing;};
    struct Step{V id,bit;bool right,undo;};
    vector<Branch> trie;
    vector<V> need;
    vector<vector<V>> children;
    vector<V> path,ordered;
    vector<Step> stack;
    using Node=pair<V,V>; // remaining height, trie index
    vector<Node> heap;
    vector<V> rank;
    vector<D> labels;
    vector<V> position;
    Method method;
    Stats& info;
    explicit Codes(V n,Method mode,Stats& r):rank(n),position(n),method(mode),info(r){}
    Node merge(Node u,Node v){
        V j=PortalMap::limit(trie.size());
        trie.push_back({u.second,v.second});
        return {1+max(u.first,v.first),j};
    }
    // The per-child penalties are the already optimal heights of its
    // subtree. Fixed uses equal-length sibling codes and is a control.
    void assemble(V x){
        auto& c=children[x];
        if(c.empty())return;
        if(c.size()==1){
            trie[x].left=c[0];need[x]=need[c[0]]+1;return;
        }
        heap.clear();
        for(V v:c)heap.emplace_back(need[v],v);
        if(method==Method::fixed){
            heap.resize(bit_ceil(c.size()),{0,missing});
            for(size_t n=heap.size();n>1;n/=2)
                for(size_t i=0;i<n;i+=2)heap[i/2]=merge(heap[i],heap[i+1]);
        }else{
            auto before=greater<Node>();
            make_heap(heap.begin(),heap.end(),before);
            auto take=[&](){
                pop_heap(heap.begin(),heap.end(),before);
                auto z=heap.back();heap.pop_back();return z;
            };
            while(heap.size()>1){
                auto a=take(),b=take();
                heap.push_back(merge(a,b));push_heap(heap.begin(),heap.end(),before);
            }
        }
        auto [value,u]=heap.front();
        // Make the last merge coincide with the original vertex x.
        trie[x]=trie[u];need[x]=value;
        if(u+1!=trie.size())throw logic_error("invalid prefix tree root");
        trie.pop_back();
    }
    void build(const PortalMap& m,const vector<V>& parent,const vector<V>& members,V& words){
        ordered.clear();
        for(V x:members)if(m.node[x].depth)ordered.push_back(x);
        sort(ordered.begin(),ordered.end(),[&](V x,V y){return pair{m.node[x].depth,x}<pair{m.node[y].depth,y};});
        V n=PortalMap::limit(ordered.size());info.low+=n;info.vertices+=members.size();++info.cells;
        children.resize(n);for(auto& a:children)a.clear();
        need.assign(n,0);trie.assign(n,Branch{});
        for(V i=0;i<n;++i){
            V x=ordered[i],p=parent[x];rank[x]=i;auto& a=m.node[x];
            if(!i){if(a.depth!=1)throw logic_error("missing root");continue;}
            if(a.depth==1||m.node[p].cell!=a.cell||m.node[p].depth+1!=a.depth||rank[p]>=i)
                throw logic_error("not a single low subtree");
            children[rank[p]].push_back(i);
        }
        for(V x=n;x--;)assemble(x);
        V length=n?need[0]+1:0;
        words=max(1u,V((U(length)+31)/32));
        info.steps+=length;info.peak=max<U>(info.peak,length);
        info.paths+=length*U(n);
        info.wide+=U(words>2)*members.size();
        info.words+=2*U(words)*members.size();
        for(V x:members){
            position[x]=PortalMap::limit(labels.size());
            labels.resize(labels.size()+size_t(2)*words);
        }
        if(!n)return;
        stack.clear();path.assign(2*words,0);stack.push_back({0,0,false,false});
        while(!stack.empty()){
            auto [u,bit,right,undo]=stack.back();stack.pop_back();
            if(u==missing)continue;
            if(bit>=length)throw logic_error("bad path length");
            V b=bit/32,mask=1u<<(bit%32);
            if(undo){
                path[b]&=~mask;path[b+words]&=~mask;continue;
            }
            if(right)path[b]|=mask;
            if(u<n){
                path[b+words]|=mask;
                V x=ordered[u];info.bits+=bit+1;
                info.depth+=m.node[x].depth;
                copy(path.begin(),path.end(),labels.begin()+position[x]);
            }
            stack.push_back({u,bit,right,true});
            auto [l,r]=trie[u];
            if(r!=missing)stack.push_back({r,bit+1,true,false});
            if(l!=missing)stack.push_back({l,bit+1,false,false});
        }
    }
    void run(PortalMap& m,const vector<V>& parent){
        vector<vector<V>> group(m.cells.size());
        for(V v=1;v<m.node.size();++v)group[m.node[v].cell].push_back(v);
        for(V b=1;b<m.cells.size();++b)build(m,parent,group[b],m.cells[b].trace);
        m.cells[0].trace=1;
    }
};
// Consume a symbolic geometry, preserving portal positions. Local
// distances go backwards immediately before the ports. Only composite
// indices are moved to accommodate the optional two path strings.
#ifdef LAB_REUSED_PATHS
inline Stats expand(LiftMaps& store,Method mode,V keep=4){
#else
inline Stats expand(LiftMaps& store,Method mode){
#endif
    Stats info;
    auto& base=*store.maps.at(0);
    check(mode<=Method::minimax&&base.parent.size()==base.node.size(),"bad lineage input");
    for(V t=0;t<store.maps.size();++t){
#ifdef LAB_REUSED_PATHS
        if(t==keep)break;
#endif
        auto& m=*store.maps[t];auto& f=*store.rows[t];
        check(f.symbolic_bytes&&!f.runs&&!f.guarded&&store.lift[t].rect.empty()&&!m.cells[0].trace,
              "expected an untouched lazy level");
        auto begin=now();
        bool coded=mode>=Method::fixed,join=mode!=Method::separate;
        size_t maximum=0;
        auto old=info.words;
        unique_ptr<Codes> source;
        if(coded){
            source=make_unique<Codes>(V(m.node.size()),mode,info);
            source->run(m,base.parent);
        }else if(join)for(auto& a:m.cells)a.trace=adjacent;
        size_t local=0;
        if(join)for(auto& a:m.node)local+=a.depth;
        info.encode_s+=now()-begin;
        begin=now();
        size_t size=f.words+local+(info.words-old);
        PortalMap::limit(size);
        vector<D> flat(size);
        auto shift=[&](V b,uint16_t& pos){
            auto& cell=m.cells[b];V h=cell.port.size();
            if(pos<h)return;
            U z=pos+2*U(cell.trace);
            if(z>UINT16_MAX)throw overflow_error("too many composite columns after path insertion");
            pos=uint16_t(z);
        };
        if(coded)for(V b=1;b<f.rows.size();++b){
            auto& r=f.rows[b];V i=0;
            for(auto e:r.targets)for(;i<e.end;++i){shift(b,r.pairs[i].a);shift(e.cell,r.pairs[i].b);}
            if(i!=r.pairs.size())throw logic_error("unclassified transfer term");
        }
        size_t j=0;
        for(V x=1;x<m.node.size();++x){
            auto& a=m.node[x];auto& cell=m.cells[a.cell];auto& plan=f.book[a.cell];
            V h=V(cell.port.size()),saved=a.arm;
            if(join)for(V i=a.depth;i--;)flat[j++]=base.local[a.local+i];
            a.arm=PortalMap::limit(j);
            if(h)copy_n(m.arm.data()+saved,h,flat.data()+j);
            j+=h;
            if(coded){
                V z=cell.trace;
                copy_n(source->labels.data()+source->position[x],size_t(2)*z,flat.data()+j);
                j+=size_t(2)*z;
            }
            if(!plan.ends.empty()){
                plan.extend(flat.data()+a.arm,flat.data()+j);
                j+=plan.ends.size();
            }
            maximum=max(maximum,j-a.arm);
        }
        if(j!=size)throw logic_error("wrong size of integrated rows");
        m.arm.swap(flat);
        vector<Factor::Plan>().swap(f.book);f.symbolic_bytes=0;
        info.write_s+=now()-begin;info.local+=local;info.raw+=f.words;
        info.extra=max<U>(info.extra,maximum);
    }
    if(mode!=Method::separate){
        info.avoid=base.local.size();
        vector<D>().swap(base.local);
        if(mode>=Method::fixed)vector<V>().swap(base.parent);
    }
    return info;
}
} // namespace lab::lineage
