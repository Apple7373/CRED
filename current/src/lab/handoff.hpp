#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

// Only region memberships are charged. A shared directory of active IDs
// is maintained separately. In an overlap both neighbouring levels must
// be readable; otherwise only the indicated primary one is required.
namespace lab::handoff {
using V=std::uint32_t;
using U=std::uint64_t;
inline constexpr V none=UINT32_MAX;
inline U ceildiv(U x,U d){return x/d+bool(x%d);}
struct Band{V first,last;};
struct State{
    V main=0,extra=none,count=0,lo=0,hi=0;
    V length(V tier,V m)const{return tier==main?m:tier==extra?count:0;}
    bool stable(V m)const{return m>=lo&&m<=hi;}
};
// Checks a pair of consecutive compulsory overlap bands. a is the
// highest count in the left band, b the lowest in the right band.
inline bool gap(V a,V b,V r){
    if(r<3||a<3||b<=a)return false;
    U s=ceildiv(a-2,r-2);
    return U(r)*(b-a)>=U(a)+b+2*(s-1);
}
inline V minimum(V a,V b){
    if(a<3||b<=a)throw std::invalid_argument("invalid service gap");
    if(!gap(a,b,UINT32_MAX))throw std::overflow_error("membership bound");
    V l=3,h=V(std::min<U>(U(a)+b,UINT32_MAX));
    while(l<h){
        V mid=l+(h-l)/2;
        if(gap(a,b,mid))h=mid;else l=mid+1;
    }
    return l;
}
struct Policy{
    V n,residual;
    std::vector<Band> bands;
    Policy(V n,std::vector<Band> v,V r):n(n),residual(r),bands(std::move(v)){
        if(!n||n==none||r<3||bands.size()>=none)throw std::invalid_argument("invalid capacity");
        V last=0;
        for(auto a:bands){
            if(a.first<3||a.first<=last||a.last<a.first||a.last>n)
                throw std::invalid_argument("overlapping or invalid service bands");
            if(last&&!gap(last,a.first,r))throw std::invalid_argument("infeasible registration budget");
            last=a.last;
        }
    }
    V size()const{return V(bands.size()+1);}
    State at(V m)const{
        if(m>n)throw std::out_of_range("count");
        auto j=std::lower_bound(bands.begin(),bands.end(),m,[](Band h,V b){return h.last<b;});
        V i=V(j-bands.begin());
        if(j!=bands.end()&&m>=j->first)return {i,i+1,m,j->first,j->last};
        // In the interior either neighbour can be partly registered.
        // The gap inequality prevents two nonempty partial prefixes.
        V lo=0,hi=n;
        if(i){
            V a=bands[i-1].last;
            U retired=U(residual-2)*(m-a);
            if(retired<a-2u)return {i,i-1,a-V(retired),m,m};
            lo=a+V(ceildiv(a-2,residual-2));
        }
        if(j!=bands.end()){
            V b=j->first;
            U credit=U(residual)*(b-m);
            if(credit<b)return {i,i+1,b-V(credit),m,m};
            hi=b-V(ceildiv(b,residual));
        }
        return {i,none,0,lo,hi};
    }
    std::size_t bytes()const{return sizeof(*this)+sizeof(Band)*bands.capacity();}
};
struct Registry{
    const Policy& policy;
    State state;
    std::vector<V> order,rank;
    Registry(const Policy& p,const std::vector<V>& active)
        :policy(p),state(p.at(V(active.size()))),order(active),rank(std::size_t(p.n)+1,none){
        if(order.size()>p.n)throw std::invalid_argument("too many initial IDs");
        for(V i=0;i<order.size();++i){
            V x=order[i];
            if(!x||x>p.n||rank[x]!=none)throw std::invalid_argument("bad initial ID");
            rank[x]=i;
        }
    }
    std::size_t bytes()const{return sizeof(*this)+sizeof(V)*(order.capacity()+rank.capacity());}
    V size()const{return V(order.size());}
    bool live(V x)const{return x&&x<rank.size()&&rank[x]!=none;}
    V length(V i)const{return state.length(i,size());}
    template<class Write>void init(Write&& write)const{
        for(V x:order)write(state.main,'i',x);
        for(V i=0;i<state.count;++i)write(state.extra,'i',order[i]);
    }
    // At most two moves in the active array. Survivors of each old
    // registered set are a prefix of the new array.
    inline void erase_at(V at,V prefix){
        V x=order[at],m=size();
        if(at<prefix&&prefix<m){
            V y=order[prefix-1];rank[y]=at;order[at]=y;
            at=prefix-1;
        }
        V z=order.back();rank[z]=at;order[at]=z;
        rank[x]=none;order.pop_back();
    }
    template<class Write>V change(char op,V x,Write&& write){
        if(!x||x>policy.n||(op!='d'&&op!='i'))throw std::invalid_argument("bad edit");
        V at=rank[x],m=size();
        bool del=op=='d';
        if(del==(at==none))throw std::invalid_argument("invalid membership transition");
        V next=del?m-1:m+1;
        if(state.stable(next)){
            if(del)erase_at(at,state.count);
            else{order.push_back(x);rank[x]=m;}
            write(state.main,op,x);
            if(state.extra==none)return 1;
            state.count=next;write(state.extra,op,x);
            return 2;
        }
        const State want=policy.at(next);
        V used=0;
        bool hit=del&&at<state.count;
        if(del){
            write(state.main,'d',x);++used;
            if(hit){write(state.extra,'d',x);++used;}
            erase_at(at,state.count);
        }else{order.push_back(x);rank[x]=m;}
        auto left=[&](V i){return i==state.main?m-V(del):i==state.extra?state.count-V(hit):0u;};
        auto shed=[&](V i){
            V keep=want.length(i,next);
            for(V j=left(i);j>keep;--j){write(i,'d',order[j-1]);++used;}
        };
        auto fill=[&](V i){
            V p=want.length(i,next);
            for(V j=left(i);j<p;++j){write(i,'i',order[j]);++used;}
        };
        shed(state.main);if(state.extra!=none)shed(state.extra);
        fill(want.main);if(want.extra!=none)fill(want.extra);
        state=want;
        return used;
    }
};
} // namespace lab::handoff
