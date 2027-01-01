#pragma once
#include "transfer.hpp"
#include "rank.hpp"
namespace lab {
// Collapse several real meeting vertices into one pair of certified
// potentials. Only distances strictly below rho need exact recovery.
// Long entries are not known and are capped at rho. Never treat a score
// at or above min_arm(query)+rho as a feasible answer from this encoding.
struct Capped {
    using Term=Transfer::Term;
    using Witness=Transfer::Builder::Witness;
    static void combine(const PortalMap::Cell& a,const PortalMap::Cell& b,D rho,
                        vector<Term>& labels,vector<Witness>& names,atomic<uint64_t>& sequence){
        if(labels.empty()||names.size()!=labels.size()||labels.front().d>=rho)
            throw logic_error("invalid capped target");
        while(labels.back().d>=rho){labels.pop_back();names.pop_back();}
        if(all_of(names.begin(),names.end(),[&](auto p){return p.peak==names.front().peak;}))return;
        using Group=TightSet::Set;
        vector<V> li(a.port.size(),UINT32_MAX),ri(b.port.size(),UINT32_MAX),l,r,hub;
        vector<Group> groups;
        for(size_t i=0;i<labels.size();i++){
            auto p=labels[i];
            if(li[p.a]==UINT32_MAX){li[p.a]=l.size();l.push_back(p.a);}
            if(ri[p.b]==UINT32_MAX){ri[p.b]=r.size();r.push_back(p.b);}
            V key=names[i].peak;
            size_t h=find(hub.begin(),hub.end(),key)-hub.begin();
            if(h==hub.size()){hub.push_back(key);groups.emplace_back();}
            groups[h].push_back({li[p.a],ri[p.b]});
        }
        TightSet mat(l.size(),r.size());
        fill(mat.cost.begin(),mat.cost.end(),rho);
        // Recover only the relevant submatrix using short pairs and the
        // two local metrics: no all-pairs oracle or extra graph search.
        for(auto p:labels)for(V i=0;i<l.size();i++){
            auto first=uint64_t(a.d(l[i],p.a))+p.d;if(first>=rho)continue;
            for(V j=0;j<r.size();j++){
                auto& c=mat.at(i,j);c=min<uint64_t>(c,first+b.d(p.b,r[j]));
            }
        }
        vector<V> ref(mat.cost.size(),UINT32_MAX);
        for(V i=0;i<labels.size();i++){
            auto p=labels[i];V x=li[p.a],y=ri[p.b];
            if(mat.at(x,y)!=p.d)throw logic_error("inexact short boundary entry");
            ref[x*mat.m+y]=i;
        }
        stable_sort(groups.begin(),groups.end(),[](auto& x,auto& y){return x.size()<y.size();});
        mat.merge(groups);
        if(groups.size()==hub.size())return;
        for(auto& g:groups){
            auto id=[&](TightSet::Pair p){return ref[p.first*mat.m+p.second];};
            V real=names[id(g[0])].peak;
            if(all_of(g.begin(),g.end(),[&](auto p){return names[id(p)].peak==real;}))continue;
            vector<int64_t> u,v;
            if(!mat.feasible(g,true,&u,&v))throw logic_error("uncertified virtual column");
            V token=PortalMap::limit(sequence.fetch_add(1));
            for(auto [x,y]:g){
                auto order=ref[x*mat.m+y];
                if(u[x]<0||v[y]<0||u[x]+v[y]!=labels[order].d)throw logic_error("bad capped potentials");
                names[order]={token,D(u[x])};
            }
        }
    }
};
} // namespace lab
