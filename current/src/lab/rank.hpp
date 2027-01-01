#pragma once
#include "base.hpp"
namespace lab {
// Minimum number of SAFE additive terms on an extended boundary matrix.
// An admissible term u(i)+v(j) majorizes ALL Mij, even if only some entries
// are required to be tight. This is a structural offline audit, not a
// per-query algorithm. Distances and potential differences use 64-bit sums.
struct TightSet {
    using Z=int64_t;
    using Pair=pair<V,V>;
    using Set=vector<Pair>;
    V n,m;
    vector<D> cost;
    TightSet(V nr,V nc):n(nr),m(nc),cost(size_t(nr)*nc){}
    D& at(V i,V j){return cost[size_t(i)*m+j];}
    Z get(V i,V j)const{return cost[size_t(i)*m+j];}
    bool conflict(Pair a,Pair b)const{
        auto [i,j]=a;auto [r,s]=b;
        return get(i,j)+get(r,s)<get(i,s)+get(r,j);
    }
    // Substitute v(j)=M(i,j)-u(i) at every required equality. The resulting
    // constraints u(r)>=u(i)+M(r,j)-M(i,j) are feasible iff no positive
    // cycle occurs. Optional reconstruction verifies every inequality.
    bool feasible(const Set& edges,bool verify=false,vector<Z>* left=nullptr,vector<Z>* right=nullptr)const{
        vector<Z> u(n);
        for(V pass=0;pass<n;pass++){
            bool changed=false;
            for(auto [i,j]:edges){
                Z base=u[i]-get(i,j);
                for(V r=0;r<n;r++)if(u[r]<base+get(r,j)){u[r]=base+get(r,j);changed=true;}
            }
            if(changed){if(pass+1==n)return false;continue;}
            if(verify||left||right){
                Z shift=*min_element(u.begin(),u.end());for(auto& e:u)e-=shift;
                vector<Z> v(m);
                for(V j=0;j<m;j++)for(V i=0;i<n;i++)v[j]=max(v[j],get(i,j)-u[i]);
                for(auto [i,j]:edges)if(u[i]+v[j]!=get(i,j))throw logic_error("lost tight equality");
                for(V i=0;i<n;i++)for(V j=0;j<m;j++)if(u[i]+v[j]<get(i,j))throw logic_error("unsafe additive term");
                if(left)*left=u;
                if(right)*right=v;
            }
            return true;
        }
        return false;
    }
    void merge(vector<Set>& classes)const{
        for(V i=0;i<classes.size();i++){
            for(V j=i+1;j<classes.size();){
                bool bad=false;
                for(auto a:classes[i]){
                    for(auto b:classes[j])if(conflict(a,b)){bad=true;break;}
                    if(bad)break;
                }
                if(!bad){
                    auto both=classes[i];both.insert(both.end(),classes[j].begin(),classes[j].end());
                    if(feasible(both,true)){
                        classes[i]=move(both);classes.erase(classes.begin()+j);continue;
                    }
                }
                ++j;
            }
        }
    }
    struct Bounds{V lower,upper,greedy;bool capped;};
    Bounds audit(vector<Set> classes,V limit=3000)const{
        // Every class is certified by one real meeting vertex. Search for
        // a pairwise-incompatible transversal, using small classes first.
        for(auto& edges:classes)if(edges.empty())throw logic_error("empty witness class");
        stable_sort(classes.begin(),classes.end(),[](auto& a,auto& b){return a.size()<b.size();});
        V count=classes.size(),best=0,steps=0;Set chain,certificate;
        auto extend=[&](auto&& self,V idx)->void{
            if(steps>=limit || chain.size()+count-idx<=best)return;
            for(auto p:classes[idx]){
                if(++steps>limit)return;
                bool good=true;for(auto q:chain)if(!conflict(p,q)){good=false;break;}
                if(!good)continue;
                chain.push_back(p);
                if(chain.size()>best){best=chain.size();certificate=chain;}
                self(self,idx+1);chain.pop_back();
                if(best==count || steps>=limit)return;
            }
            self(self,idx+1);
        };
        extend(extend,0);
        for(size_t i=0;i<certificate.size();i++)for(size_t j=0;j<i;j++)if(!conflict(certificate[i],certificate[j]))
            throw logic_error("invalid incompatibility clique");
        // If not tight, try merging whole classes. A successful merge is
        // certified by potentials; failure is not a lower bound.
        if(best<count)merge(classes);
        if(best>classes.size())throw logic_error("rank certificate contradiction");
        return {best,count,V(classes.size()),steps>=limit};
    }
};
} // namespace lab
