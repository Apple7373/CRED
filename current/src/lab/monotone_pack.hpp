#pragma once
#include "base.hpp"
// Each required unpadded slice is strictly increasing in the same total
// order. This eliminates cycles of nonempty proper overlaps. Verify a
// weighted matching dual in addition to constructing the actual tape.
namespace lab::monotone {
using List=vector<V>;
using U=uint64_t;
struct Packing{
    List tape,offset;
    U count=0,total=0,unique=0,distinct=0,maximal=0,standalone=0,joined=0,edges=0,saved=0,dual=0;
    struct Pair{V left,right,gain;};
    explicit Packing(const vector<List>& requests):offset(requests.size()){
        count=requests.size();
        map<List,V> seen;vector<List> words;List names;
        V longest=0;
        for(auto& s:requests){
            if(s.empty()||adjacent_find(s.begin(),s.end(),greater_equal<V>())!=s.end())
                throw invalid_argument("expected a strictly increasing nonempty slice");
            auto [p,ok]=seen.try_emplace(s,words.size());names.push_back(p->second);
            total+=s.size();
            if(ok){words.push_back(s);distinct+=s.size();longest=max(longest,V(s.size()));}
        }
        V n=words.size();unique=n;
        List owner(n),within(n),next(n,n),prev(n,n),weight(n),at(n);
        iota(owner.begin(),owner.end(),0);
        List part;
        // Each word is assigned directly to its longest container. Its
        // container must itself be maximal by transitivity of inclusion.
        for(V i=0;i<n;++i){
            auto& s=words[i];
            for(V left=0;left<s.size();++left){
                part.clear();
                for(V j=left;j<s.size();++j){
                    part.push_back(s[j]);
                    auto p=seen.find(part);if(p==seen.end())continue;
                    V a=p->second;
                    if(words[owner[a]].size()<s.size()){owner[a]=i;within[a]=left;}
                }
            }
        }
        vector<Pair> arcs;
        for(V i=0;i<n;++i)if(owner[i]==i){++maximal;standalone+=words[i].size();}
        for(V width=longest;width>0;--width){
            map<List,List> prefix;
            for(V j=0;j<n;++j)if(owner[j]==j&&words[j].size()>width){
                auto& s=words[j];part.assign(s.begin(),s.begin()+width);prefix[part].push_back(j);
            }
            for(V i=0;i<n;++i)if(owner[i]==i&&words[i].size()>width){
                auto& s=words[i];part.assign(s.end()-width,s.end());
                auto p=prefix.find(part);if(p==prefix.end())continue;
                for(V j:p->second){
                    check(words[i].back()<words[j].back(),"non-increasing overlap edge");
                    arcs.push_back({i,j,width});
                    if(next[i]==n&&prev[j]==n){
                        next[i]=j;prev[j]=i;weight[i]=width;++joined;saved+=width;
                    }
                }
            }
        }
        edges=arcs.size();
        List left(n),right(n);
        // On a matched edge i -> j enforce L_i + R_j = w_i. On a
        // previously unmatched right vertex R is zero. Integer relaxation
        // obtains a certificate; no fractional objective is accepted.
        for(V pass=0;;++pass){
            bool change=false;
            for(auto e:arcs){
                auto p=prev[e.right];V r=p==n?0:weight[p]-left[p];
                if(left[e.left]+r>=e.gain)continue;
                left[e.left]=e.gain-r;
                if(left[e.left]>weight[e.left])throw logic_error("cannot certify packing");
                change=true;
            }
            if(!change)break;
            check(pass<n,"positive cycle in packing dual");
        }
        for(V i=0;i<n;++i){
            if(next[i]!=n)right[next[i]]=weight[i]-left[i];
        }
        for(auto e:arcs)if(left[e.left]+right[e.right]<e.gain)throw logic_error("dual gap");
        for(V i=0;i<n;++i)dual+=left[i]+right[i];
        check(dual==saved,"overlap lower bound");
        tape.reserve(standalone-saved);
        V copied=0;
        for(V i=0;i<n;++i)if(owner[i]==i&&prev[i]==n){
            V overlap=0;
            for(V j=i;j!=n;j=next[j]){
                auto& s=words[j];at[j]=V(tape.size()-overlap);++copied;
                tape.insert(tape.end(),s.begin()+overlap,s.end());overlap=weight[j];
            }
        }
        check(copied==maximal&&tape.size()+dual==standalone,"packing size");
        for(V i=0;i<requests.size();++i){
            V name=names[i],a=owner[name];offset[i]=at[a]+within[name];
            auto& s=requests[i];
            if(owner[a]!=a||offset[i]+s.size()>tape.size()||!equal(s.begin(),s.end(),tape.begin()+offset[i]))
                throw logic_error("bad substring placement");
        }
    }
};
} // namespace lab::monotone
