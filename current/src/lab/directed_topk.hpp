#pragma once
#include "directed_index.hpp"

namespace lab::dr {
struct Online {
    const Pendants& trees;
    const RegionMap& m;
    struct Value{V id,root,pos;Cost down;};
    struct Bag{vector<Value> slot;V n=0;};
    struct Counts{
        size_t targets=0,hits=0,terms=0,local=0,live=0,same=0,rejected=0;
    } count;
    vector<Bag> bag;
    vector<V> position;
    Online(const Pendants& t,const RegionMap& map,const vector<V>& init={}):trees(t),m(map),
            bag(map.cell.size()),position(t.path.size(),UINT32_MAX){
        for(V y=1;y<t.path.size();++y)++bag[m.loc[t.path[y].root].cell].n;
        for(auto& b:bag){b.slot.resize(b.n);b.n=0;}
        for(V y:init)change('i',y);
    }
    bool live(V y)const{return position[y]!=UINT32_MAX;}
    void change(char op,V y){
        if(!y||y>=position.size()||(op!='i'&&op!='d')||live(y)!=(op=='d'))
            throw invalid_argument("invalid directed update");
        auto& p=trees.path[y];auto a=m.loc[p.root];auto& b=bag[a.cell];
        if(op=='i'){
            b.slot[b.n]={y,p.root,a.pos,p.inward()};position[y]=b.n++;
        }else{
            V i=position[y];auto e=b.slot[--b.n];b.slot[i]=e;position[e.id]=i;
            position[y]=UINT32_MAX;
        }
    }
    Cost distance(V x,V y)const{
        auto& a=trees.path.at(x);auto& b=trees.path.at(y);
        if(a.root==b.root)return trees.tree(x,y);
        return dr::plus(a.outward(),m.distance(a.root,b.root),b.inward());
    }
    template<bool Profile=false> Best ask(V x,V k){
        if(!x||x>=position.size())throw out_of_range("directed source");
        Best ans;if(!k)return ans;
        auto& p=trees.path[x];auto a=m.loc[p.root];auto& r=m.cell[a.cell];auto& b=bag[a.cell];
        Cost bound=inf,shift=p.outward();
        auto offer=[&](V y,Cost w){
            if(w>bound||w>=inf)return;
            if(ans.size()==k){
                if(ans.front()<=Item{w,y})return;
                pop_heap(ans.begin(),ans.end());ans.back()={w,y};
                push_heap(ans.begin(),ans.end());
            }else{
                if(ans.empty())ans.reserve(min<size_t>(k,position.size()-1));
                ans.emplace_back(w,y);
                if(ans.size()<k)return;
                make_heap(ans.begin(),ans.end());
            }
            bound=ans.front().first;
        };
        if constexpr(Profile)count.local+=b.n;
        for(V i=0;i<b.n;++i){
            auto e=b.slot[i];
            if(e.root==p.root){
                if constexpr(Profile)++count.same;
                offer(e.id,trees.tree(x,e.id));
            }else offer(e.id,shift+r.at(a.pos,e.pos)+e.down);
        }
        Cost mu=shift+r.mu[a.pos];
        if(mu<=bound&&mu<inf){
            V first=0;
            for(auto t:r.row){
                if(mu+t.floor>bound)break;
                if constexpr(Profile)++count.targets;
                auto& h=bag[t.cell];
                if(h.n){
                    auto& s=m.cell[t.cell];
                    if constexpr(Profile){++count.hits;count.live+=h.n;count.terms+=size_t(h.n)*(t.end-first);}
                    for(V i=0;i<h.n;++i){
                        auto e=h.slot[i];Cost prefix=shift+e.down;
                        if(prefix+t.floor>bound){if constexpr(Profile)++count.rejected;continue;}
                        Cost z=RegionMap::product(r,s,a.pos,e.pos,first,t.end);
                        offer(e.id,prefix+z);
                    }
                }
                first=t.end;
            }
        }
        if(ans.size()==k)sort_heap(ans.begin(),ans.end());else sort(ans.begin(),ans.end());
        return ans;
    }
    size_t bytes()const{
        size_t z=sizeof(*this)+ext(position)+ext(bag);
        for(auto& b:bag)z+=ext(b.slot);
        return z;
    }
};

// Optional small-reach prefix. A complete row is an exact certificate of
// exhaustion even when fewer than k live objects are reachable.
struct Reach{
    struct Row{size_t start=0;V n=0;bool complete=false;};
    vector<Row> shape;
    Best data;
    size_t complete=0;
    explicit Reach(const Digraph& g,V cap):shape(g.size()){
        check(cap&&cap<UINT32_MAX,"invalid reach cap");
        Oracle d(g);
        for(V x=1;x<g.size();++x){
            auto a=d.ask<true>(x,cap+1);
            bool done=a.size()<=cap;
            if(!done)a.pop_back();else ++complete;
            shape[x]={data.size(),V(a.size()),done};
            data.insert(data.end(),a.begin(),a.end());
        }
    }
    template<class Base>Best ask(Base& idx,V x,V k,size_t& falls)const{
        if(!k)return {};
        auto& l=shape.at(x);Best a;
        for(size_t j=l.start;j<l.start+l.n;++j)if(idx.live(data[j].second)){
            a.push_back(data[j]);if(a.size()==k)return a;
        }
        if(l.complete)return a;
        ++falls;return idx.ask(x,k);
    }
    size_t bytes()const{return sizeof(*this)+ext(shape)+ext(data);}
};
} // namespace lab::dr
