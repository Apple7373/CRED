#pragma once
#include "portal.hpp"
namespace lab {
// The common refinement works for unrelated partitions, without requiring
// a parent-child relationship between resolutions. The object owns exactly
// one list node. The optional head of the coarse list only points into
// the concatenation of its atoms. No other view needs mutable postings.
struct Refinement{
    struct Block{uint64_t mask;V word;};
    struct View{
        vector<vector<Block>> mask;
        size_t blocks=0;
        size_t bytes()const{
            size_t b=mask.capacity()*sizeof(vector<Block>);
            for(auto& v:mask)b+=v.capacity()*sizeof(Block);
            return b;
        }
    };
    struct Member{V id,x,prev,next,pos;D shift;
#ifndef LAB_MASK_ONLY
        const D* arm;
#endif
    };
    const Core& c;
    vector<const PortalMap*> maps;
    vector<View> views;
    vector<V> atom,head,where;
#ifndef LAB_MASK_ONLY
    vector<V> coarse,tail;
#endif
    vector<uint64_t> nonempty;
    vector<Member> items;
    V spare=0;
    size_t live=0,transitions=0,blocks=0;
    Refinement(const Core& c,vector<const PortalMap*> levels,const vector<V>& objs):c(c),maps(move(levels)),
        views(maps.size()),atom(maps.at(0)->node.size()),where(c.id.size()){
        V n=atom.size()-1;
        for(V i=0;i<maps.size();i++){
            check(maps[i]->node.size()==n+1,"inconsistent vertex sets");
            views[i].mask.resize(maps[i]->cells.size());
        }
        vector<V> order(n);iota(order.begin(),order.end(),1);
        auto cmp=[&](V x,V y){
            for(auto m:maps){
                V a=m->node[x].cell,b=m->node[y].cell;
                if(a!=b)return a<b;
            }
            return false;
        };
        sort(order.begin(),order.end(),cmp);
        V prev=0;
        for(V x:order){
            if(!prev||cmp(prev,x)){
                V id=head.size(),word=id/64;
                head.push_back(0);
                for(V i=0;i<maps.size();i++){
                    auto& v=views[i];auto& w=v.mask[maps[i]->node[x].cell];
                    if(w.empty()||w.back().word!=word){w.push_back({0,word});++v.blocks;++blocks;}
                    w.back().mask|=1ull<<(id%64);
                }
            }
            atom[x]=head.size()-1;prev=x;
        }
        nonempty.resize((head.size()+63)/64);
#ifndef LAB_MASK_ONLY
        coarse.resize(maps[0]->cells.size());tail.resize(head.size());
#endif
        items.reserve(objs.size()+2);items.push_back({});
        for(V x:objs)change('i',x);
        transitions=0;
    }
    void change(char op,V id){
        V z=where[id];
        if(op=='i'){
            if(z)throw logic_error("duplicate object");
            V x=c.id[id],b=atom[x],first=head[b];
            if(spare){z=spare;spare=items[z].next;}
            else{z=items.size();items.emplace_back();}
            if(!first){nonempty[b/64]|=1ull<<(b%64);++transitions;}
#ifdef LAB_MASK_ONLY
            items[z]={id,x,0,first,0,c.offset[id]};
#else
            // Nonempty atom: prepend at its existing position. Empty
            // atom: prepend to the enclosing coarse list, in any order.
            auto& r=maps[0]->node[x];auto& beginning=coarse[r.cell];
            V prev=first?items[first].prev:0;
            if(!first){tail[b]=z;first=beginning;}
            items[z]={id,x,prev,first,0,c.offset[id],maps[0]->arm.empty()?nullptr:maps[0]->arm.data()+r.arm};
            if(prev)items[prev].next=z;else beginning=z;
#endif
            if(first)items[first].prev=z;
            where[id]=head[b]=z;++live;
        }else if(op=='d'){
            if(!z)throw logic_error("inactive object");
            auto& item=items[z];V b=atom[item.x];
            if(item.prev)items[item.prev].next=item.next;
#ifdef LAB_MASK_ONLY
            else head[b]=item.next;
#else
            else coarse[maps[0]->node[item.x].cell]=item.next;
            if(head[b]==z)head[b]=(tail[b]==z)?0:item.next;
            if(tail[b]==z)tail[b]=head[b]?item.prev:0;
#endif
            if(item.next)items[item.next].prev=item.prev;
            if(!head[b]){nonempty[b/64]&=~(1ull<<(b%64));++transitions;}
            where[id]=0;item.next=spare;spare=z;--live;
        }else throw invalid_argument("unknown update");
    }
    template<class Fn>void visit(V layer,V cell,Fn inspect){
#ifndef LAB_MASK_ONLY
        if(!layer){
            for(V z=coarse[cell];z;z=items[z].next)inspect(items[z]);
            return;
        }
#endif
        for(auto e:views[layer].mask[cell]){
            uint64_t bits=nonempty[e.word]&e.mask;
            while(bits){
                V b=64*e.word+countr_zero(bits);bits&=bits-1;
#ifdef LAB_MASK_ONLY
                for(V z=head[b];z;z=items[z].next)inspect(items[z]);
#else
                for(V z=head[b];;z=items[z].next){
                    inspect(items[z]);if(z==tail[b])break;
                }
#endif
            }
        }
    }
    size_t bytes()const{
        size_t v=sizeof(*this)+maps.capacity()*sizeof(const PortalMap*)+views.capacity()*sizeof(View)
            +(atom.capacity()+head.capacity()+where.capacity())*4+nonempty.capacity()*8+items.capacity()*sizeof(Member);
#ifndef LAB_MASK_ONLY
        v+=(coarse.capacity()+tail.capacity())*4;
#endif
        for(auto& e:views)v+=e.bytes();return v;
    }
};
} // namespace lab
