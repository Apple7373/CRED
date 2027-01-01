#pragma once
#include "hierarchy.hpp"
namespace lab {
// Place every vertex on one fixed descendant leaf. The induced ownership
// partition is nested under *every* compatible cut of the elimination tree.
// A cut is only used while constructing the portal geometry. The ancestor
// maps and any live memberships are independent of training afterwards.
struct OwnershipCut{
    using U=unsigned __int128;
    struct Value{U local=0;V count=0;};
    struct Penalty{U num=0;V den=1;};
    const vector<V>* rep=nullptr;
    vector<char> upper;
    Penalty price{};
    Value best{},other{};
    V budget=0,scans=0;
    static string decimal(U x){
        string s;
        do{s.push_back(char('0'+x%10));x/=10;}while(x);
        reverse(s.begin(),s.end());return s;
    }
    static U loss(Value x,Penalty w){return x.local*w.den+w.num*x.count;}
};
struct FixedOwners{
    using U=OwnershipCut::U;
    using Value=OwnershipCut::Value;
    using Penalty=OwnershipCut::Penalty;
    const Hierarchy& h;
    V n,m,components=0,leaves=0;
    vector<V> rep,size,pop,hist;
    // q and o refer to original pre-peel IDs. History contains one sample
    // for each historical incidence and may include repeated IDs.
    U denominator;
    V strength;
    FixedOwners(const Core& c,const Hierarchy& tree,const vector<V>& history={},V ratio=0)
      :h(tree),n(V(c.id.size()-1)),m(V(h.ord.size())),rep(m+1),size(m+1,1),pop(m+1),hist(m+1),strength(ratio){
        check(c.g.size()==size_t(m)+1&&m&&n>=m&&n<=100000000&&history.size()<=100000000&&ratio<=100,
              "fixed owner input or exact arithmetic limit");
        check(!ratio||!history.empty(),"empty positive history");
        denominator=ratio?U(ratio+1)*history.size():1;
        for(V x:h.ord){
            // Lower neighbours belong to x's subtree. Descend as far as
            // possible along a real edge; use the ID for deterministic ties.
            V via=0;
            for(auto y:c.g[x])if(h.rank[y.v]<h.rank[x]&&
               (!via||h.depth[y.v]>h.depth[via]||(h.depth[y.v]==h.depth[via]&&y.v<via)))via=y.v;
            if(size[x]==1){
                check(!via,"leaf has a lower neighbour");
                rep[x]=x;++leaves;
            }else{
                check(via&&rep[via],"a filled child needs an original lower neighbour");
                rep[x]=rep[via];
            }
            if(V p=h.parent[x])size[p]+=size[x];else ++components;
        }
        for(V i=1;i<=n;i++)++pop[rep[c.id[i]]];
        for(V v:history){check(v&&v<=n,"bad history ID");++hist[rep[c.id[v]]];}
        for(V x:h.ord)if(V p=h.parent[x]){pop[p]+=pop[x];hist[p]+=hist[x];}
        // sum pop[root] = n, sum history[root] = |history|.
        words=history.size();
    }
    size_t words=0;
    // Optional exact scalar-term cost for PackedTier::inside. A pair at
    // the same core root never uses a scalar min-plus term. Its tree walk
    // and the event of reaching that root are independent of the cut.
    vector<V> boundary;
    vector<U> objective;
    bool count_terms()const{return !objective.empty();}
    void terms(const Core& c,const vector<V>& history){
        check(n<=25000000&&history.size()<=1000000&&strength<=8&&words==history.size(),
              "term cost exceeds arithmetic guard");
        vector<V> q(m+1),u(m+1),delegated(m+1),begin(m+1),end(m+1);
        for(V i=1;i<=n;++i)++q[c.id[i]];
        for(V i:history)++u[c.id[i]];
        for(V v:h.ord)++delegated[rep[v]];
        // DFS preorder ranges without recursive calls or child lists.
        for(auto it=h.ord.rbegin();it!=h.ord.rend();++it){
            V x=*it;
            begin[x]=end[h.parent[x]];end[h.parent[x]]+=size[x];
            end[x]=begin[x]+1;
        }
        // eq[x] = mass of equal-root pairs inside the actual subtree.
        // kept[x] = their mass after delegation to descendant leaves.
        vector<U> eq(m+1),kept(m+1),common(m+1);
        boundary.assign(m+1,0);objective.assign(m+1,0);
        auto cross=[&](V points,V samples){
            return U(points)*(strength?U(words)*points+U(strength)*n*samples:U(points));
        };
        for(V x:h.ord){
            U f=cross(q[x],u[x]);eq[x]=f;kept[rep[x]]+=f;
        }
        for(V x:h.ord){
            check(end[x]-begin[x]==size[x]&&delegated[x]>=size[x],"bad subtree counts");
            V ports=V(h.up[x].size())+(delegated[x]-size[x]);
            for(auto e:h.up[x]){
                auto j=begin[rep[e.v]];
                if(begin[x]<=j&&j<end[x])--ports;
            }
            boundary[x]=ports;
            common[x]+=cross(q[x],u[x])-eq[x];
            objective[x]=common[x]+(cross(pop[x],hist[x])-kept[x])*ports;
            if(V p=h.parent[x]){
                q[p]+=q[x];u[p]+=u[x];eq[p]+=eq[x];kept[p]+=kept[x];
                delegated[p]+=delegated[x];common[p]+=common[x];
            }
        }
    }
    U object_mass(V x)const{
        return strength?U(words)*pop[x]+U(strength)*n*hist[x]:pop[x];
    }
    U same(V x)const{return count_terms()?objective[x]:U(pop[x])*object_mass(x);}
    V target(V threshold)const{
        // Number of maximal subtrees smaller than threshold. A leaf is
        // always a possible cell, even for an extreme threshold of one.
        V count=0;
        for(V x:h.ord)if((size[x]==1||size[x]<threshold)&&
              (!h.parent[x]||size[h.parent[x]]>=threshold))++count;
        return count;
    }
    // A control with exactly the usual subtree-size cutoff, but with the
    // same fixed leaf convention as the cost-aware cuts.
    OwnershipCut threshold(V width)const{
        OwnershipCut cut;cut.rep=&rep;cut.upper.assign(m+1,0);
        cut.budget=target(width);
        for(V v:h.ord){
            cut.upper[v]=size[v]>1&&size[v]>=width;
            if(!cut.upper[v]&&(!h.parent[v]||size[h.parent[v]]>=width)){
                ++cut.best.count;cut.best.local+=same(v);
            }
        }
        cut.other=cut.best;return cut;
    }
    Value evaluate(Penalty price,vector<Value>& sub,vector<char>& take)const{
        check(price.den,"empty slope denominator");
        fill(sub.begin(),sub.end(),Value{});
        for(V x:h.ord){
            Value whole{same(x),1};
            take[x]=!sub[x].count||OwnershipCut::loss(whole,price)<=OwnershipCut::loss(sub[x],price);
            if(take[x])sub[x]=whole;
            auto& p=sub[h.parent[x]];
            p.local+=sub[x].local;p.count+=sub[x].count;
        }
        return sub[0];
    }
    // The secant slopes are rational. No floating point in the decisions.
    // Ties choose the coarsest cost minimizer. If the requested cardinality
    // lies strictly inside a jump, return its feasible (coarser) side.
    OwnershipCut solve(V budget)const{
        check(budget>=components,"cell budget smaller than component count");
        OwnershipCut cut;cut.rep=&rep;cut.budget=budget;
        vector<Value> sub(m+1);vector<char> take(m+1);
        auto run=[&](Penalty p){
            cut.price=p;++cut.scans;
            return cut.best=evaluate(p,sub,take);
        };
        auto fine=run({0,1});
        if(fine.count>budget){
            Value coarse{};
            for(V x:h.ord)if(!h.parent[x]){coarse.local+=same(x);++coarse.count;}
            while(true){
                check(coarse.count<=budget&&fine.count>budget&&coarse.local>=fine.local,
                      "unordered cut hull");
                auto mid=run({coarse.local-fine.local,fine.count-coarse.count});
                if(mid.count==budget){cut.other=mid;break;}
                auto test=OwnershipCut::loss(mid,cut.price);
                auto line=OwnershipCut::loss(coarse,cut.price);
                check(test<=line&&mid.count>=coarse.count&&mid.count<=fine.count,
                      "incorrect supporting slope");
                if(test==line){
                    check(mid.count==coarse.count&&mid.local==coarse.local,"inconsistent coarsening tie");
                    cut.other=fine;break;
                }
                check(mid.count<fine.count&&mid.count>coarse.count,"no progress on lower hull");
                if(mid.count<budget)coarse=mid;else fine=mid;
            }
        }else cut.other=fine;
        cut.upper.assign(m+1,0);
        for(auto i=h.ord.rbegin();i!=h.ord.rend();++i){
            V x=*i;cut.upper[x]=(!h.parent[x]||cut.upper[h.parent[x]])&&!take[x];
        }
        return cut;
    }
    // Check induced population counts and loss against actual original
    // vertex ownership after attachments, not the pre-assignment subtrees.
    template<class Map>void audit(const Core& c,const Map& m0,const OwnershipCut& a,
                                   const vector<V>& prior)const{
        size_t count=m0.cells.size();
        check(count==size_t(a.best.count)+1,"wrong cut cardinality");
        vector<V> p(count),hist0(count),root(count);
        for(V v:h.ord){
            auto& x=m0.node[v];V b=x.cell;
            check(b&&b<count&&bool(x.depth)!=bool(a.upper[v])&&b==m0.node[rep[v]].cell,"unfixed owner");
            if(x.depth==1){check(!root[b],"two interior roots");root[b]=v;}
        }
        for(V i=1;i<=n;i++)++p[m0.node[c.id[i]].cell];
        for(V i:prior)++hist0[m0.node[c.id[i]].cell];
        U moment=0;
        for(V i=1;i<count;i++){
            V r=root[i];
            check(r&&p[i]==pop[r]&&hist0[i]==hist[r],"transferred counts disagree");
            if(count_terms())check(boundary[r]==m0.cells[i].port.size(),"wrong induced port count");
            moment+=same(r);
        }
        check(moment==a.best.local,"physical cost disagrees with tree optimizer");
    }
};
} // namespace lab
