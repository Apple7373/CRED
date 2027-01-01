#pragma once
#if !defined(LAB_LINEAGE) || !defined(LAB_FRONTIER) || !defined(LAB_RESIDENCE)
#error Enable the path, inverse and residence kernels together
#endif
#include "lineage.hpp"
#include "frontier.hpp"
namespace lab::residence {
using U=uint64_t;
enum class Mode:V {native,slab,first,reserved};
inline const string names[]={"native","slab","first","reserved"};
// One shared description of the destination row shapes. No object sampling.
struct Shape{
    V depth=0,tail=0;
};
struct Plan{
    vector<Shape> shape;
    V longest=0;
    explicit Plan(const LiftMaps& tables){
        auto& m=*tables.maps.at(0);
        check(tables.maps.size()==1&&m.cells[0].trace==1&&m.local.empty(),"single coded layer required");
        shape.resize(m.cells.size());
        for(V x=1;x<m.node.size();++x){
            auto& r=m.node[x];auto& b=shape[r.cell];
            V e=x+1==m.node.size()?PortalMap::limit(m.arm.size()):m.node[x+1].arm-m.node[x+1].depth;
            if(e<=r.arm||(b.tail&&e-r.arm!=b.tail))throw logic_error("irregular cell width");
            b.tail=e-r.arm;b.depth=max(b.depth,r.depth);
            longest=max(longest,e-r.arm+r.depth);
        }
    }
    size_t bytes()const{return sizeof(*this)+shape.capacity()*sizeof(Shape);}
};
// Chunks allocated on first use, one stack per width class. There are
// no cross-allocation differences of addresses during release.
struct Slab{
    struct Group{
        vector<unique_ptr<D[]>> pages;
        vector<D*> spare;
        size_t allocated=0,words=0;
        D* take(V length){
            if(spare.empty()){
                V count=min(64u,max(1u,32768u/length));
                size_t w=size_t(count)*length;
                auto page=make_unique_for_overwrite<D[]>(w);
                D* p=page.get();
                if(spare.capacity()<allocated+count)spare.reserve(max(2*allocated,allocated+count));
                pages.push_back(move(page));
                for(V j=count;j--;)spare.push_back(p+size_t(j)*length);
                allocated+=count;words+=w;
            }
            auto z=spare.back();spare.pop_back();return z;
        }
        size_t bytes()const{
            return 4*words+pages.capacity()*sizeof(pages[0])+spare.capacity()*sizeof(D*);
        }
    };
    static V index(V w){return w/16+bool(w%16);}
    vector<Group> bins;
    D* take(V w){V z=index(w);return bins[z].take(z*16);}
    void give(V w,D* row){bins[index(w)].spare.push_back(row);}
    size_t bytes()const{
        size_t n=bins.capacity()*sizeof(Group);
        for(auto& a:bins)n+=a.bytes();
        return n;
    }
};
// A bounded region reserves a few rows, then routes overflow to the
// immutable original. The free mask refers to addresses, not member ranks.
struct Bank {
    D* first=nullptr;
    U free=0;
    V step=0,slots=0;
    D* take(){
        if(!free)return nullptr;
        V at=countr_zero(free);free&=free-1;
        return first+size_t(at)*step;
    }
    void give(const D* p){
        size_t i=size_t(p-first)/step;
        if(i>=slots||((free>>i)&1u)||p!=first+i*step)throw logic_error("invalid cache return");
        free|=U(1)<<i;
    }
};
struct Index:PackedTier{
    frontier::Workspace inverse;
    const Plan& plan;
    Mode mode;
    Slab heap;
    vector<Bank> bank;
    unique_ptr<D[]> flat;
    U words=0,written=0,copies=0,in_use=0;
    Index(const Core& c,const FastMap& f,const Plan& s,const vector<V>& initial,Mode m)
        :PackedTier(c,f,{},1,1),plan(s),mode(m){
        static_assert(sizeof(Address)==64);
        check(m<=Mode::reserved&&maps.maps.size()==1&&!prefix,"invalid active-row study");
        check(s.longest<UINT32_MAX-15,"long row");
        if(m==Mode::slab)heap.bins.resize(Slab::index(s.longest)+1);
        if(m>=Mode::first){
            size_t n=c.id.size()-1;
            bank.resize(s.shape.size());
            for(V b=1;b<bank.size();++b){
                auto& a=bank[b];auto& q=s.shape[b];V mass=tier[0].cell[b].capacity;
                // At most 64, rounded up to three times the expected count.
                // Long double avoids overflow in the purely heuristic quota.
                auto rate=ceil(3.L*initial.size()*mass/n);
                V slots=m==Mode::first?1:V(min(64.L,max(1.L,rate)));
                a.slots=min(mass,slots);
                a.free=a.slots==64?~U(0):((U(1)<<a.slots)-1);
                U step=((U(q.depth)+15u)&~U(15))+((U(q.tail)+15u)&~U(15));
                if(!step||step>=UINT32_MAX||words>(SIZE_MAX/4-32)-step*a.slots)
                    throw overflow_error("cache width");
                a.step=V(step);words+=step*a.slots;
            }
            flat=make_unique_for_overwrite<D[]>(words+16);
            D* p=flat.get()+((16-((uintptr_t(flat.get())>>2)&15u))&15u);
            for(V b=1;b<bank.size();++b){
                auto& a=bank[b];
                if(a.slots)a.first=p+((s.shape[b].depth+15u)&~15u);
                p+=size_t(a.step)*a.slots;
            }
            words+=16;
        }
        for(V y:initial)change('i',y);
    }
    void change(char op,V id){
        if(mode==Mode::native){PackedTier::change(op,id);return;}
        if(!id||id>=address.size()||(op!='i'&&op!='d'))throw invalid_argument("bad update");
        auto& a=address[id];V b=a.cell[0];
        if((op=='i')==bool(a.pos[0]))throw logic_error("bad transition");
        const D* stored=maps.maps[0]->arm.data()+a.arm[0];
        V L=a.local_depth,w=L+plan.shape[b].tail;
        auto& h=tier[0].cell[b];
        if(op=='i'){
            D* p=mode==Mode::slab?heap.take(w)+L:bank[b].take();
            if(p){
                copy_n(stored-L,w,p-L);
                written+=w;++copies;++in_use;
            }
            PackedTier::change(op,id);
            if(p)h.item(a.pos[0]).vec=p;
        }else{
            auto p=h.item(a.pos[0]).vec;
            if(p!=stored){
                if(mode==Mode::slab)heap.give(w,const_cast<D*>(p-L));
                else bank[b].give(p);
                --in_use;
            }
            PackedTier::change(op,id);
        }
    }
    template<bool Track=false>Answer ask(V q,V k){
        if(!q||q>=address.size()||!k)throw invalid_argument("invalid query");
        if(!posts)return {};
        Answer out;
        bool ok=k<=12?query_level<16,Track,8,void,true>(0,q,k,out):
                k<=32?query_level<32,Track,16,void,true>(0,q,k,out):
                k<=64&&query_level<64,Track,16,void,true>(0,q,k,out);
        if(ok)return out;
        if constexpr(Track)++log.wide;
        return inverse.finish<Track>(*this,q,k,frontier::Method::inverse,out);
    }
    size_t bytes()const{
        return PackedTier::bytes()+sizeof(*this)-sizeof(PackedTier)-sizeof(inverse)+inverse.bytes()+
            heap.bytes()+bank.capacity()*sizeof(Bank)+words*4+(mode!=Mode::native?plan.bytes():0);
    }
};
} // namespace lab::residence
