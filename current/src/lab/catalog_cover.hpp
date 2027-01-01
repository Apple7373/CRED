#pragma once
#include "base.hpp"

// Exact unit-cost set cover. Reducing both sides is worthwhile when most
// obligations come from translations of the same few endpoint vectors.
namespace lab::catalog {
using I=int64_t;
using U=uint64_t;
struct Option {
    V left=0,right=0;
    I offset=0;
    vector<V> hits;  // sorted, distinct indices into the unreduced list
    bool listed=false,raw=false;
};
struct Cover {
    using List=vector<V>;
    const vector<Option>& choices;
    V n;
    vector<List> incidence;
    List maximal,required,packing,solution;
    U nodes=0;
    V initial=0,greedy=0,first_pass=0;
    // Certificate rows in the gap file retain their original indices.
    static bool contains(const List& a,const List& b){
        return a.size()>=b.size()&&includes(a.begin(),a.end(),b.begin(),b.end());
    }
    template<class Eligible,class Cost>
    Cover(const vector<Option>& v,V n,Eligible eligible,Cost price):choices(v),n(n),incidence(n){
        if(!n)return;
        for(V i=0;i<v.size();++i)if(eligible(v[i])&&!v[i].hits.empty())maximal.push_back(i);
        initial=V(maximal.size());
        // Drop dominated choices. Only check previous options containing
        // one rare obligation of the proposed choice.
        sort(maximal.begin(),maximal.end(),[&](V i,V j){
            auto& a=v[i];auto& b=v[j];
            if(a.hits.size()!=b.hits.size())return a.hits.size()>b.hits.size();
            if(price(a)!=price(b))return price(a)<price(b);
            return i<j;
        });
        size_t pos=0;
        for(V id:maximal){
            auto& h=v[id].hits;V pick=h.front();
            for(V a:h)if(incidence[a].size()<incidence[pick].size())pick=a;
            bool subset=false;
            for(V prev:incidence[pick])if(contains(v[prev].hits,h)){subset=true;break;}
            if(subset)continue;
            maximal[pos++]=id;
            for(V a:h)incidence[a].push_back(id);
        }
        maximal.resize(pos);first_pass=V(pos);
        // If I(x) is a subset of I(y), retaining x suffices. Iterating in
        // increasing degree keeps exactly one representative for equal rows.
        List order(n);iota(order.begin(),order.end(),0);
        for(auto& a:incidence){
            if(a.empty())throw logic_error("uncovered fixed-column requirement");
            sort(a.begin(),a.end());
        }
        stable_sort(order.begin(),order.end(),[&](V a,V b){return incidence[a].size()<incidence[b].size();});
        vector<char> gone(n);
        for(V a:order)if(!gone[a]){
            required.push_back(a);gone[a]=1;
            auto& row=incidence[a];V pick=row.front();
            for(V p:row)if(v[p].hits.size()<v[pick].hits.size())pick=p;
            for(V b:v[pick].hits)if(!gone[b]&&contains(incidence[b],row))gone[b]=1;
        }
        vector<V> left(n),sum(n);
        for(V x:required)left[x]=1;
        for(V id:maximal){
            V k=0;for(V a:v[id].hits)k+=left[a];
            for(V a:v[id].hits)if(left[a])sum[a]+=k;
        }
        auto by_size=required;
        stable_sort(by_size.begin(),by_size.end(),[&](V a,V b){return sum[a]<sum[b];});
        // A packing is a lower bound even in the unreduced matrix because
        // every discarded candidate was contained in a retained candidate.
        vector<V> avoid(n);
        auto lower=[&](const List& rows,List* witness){
            fill(avoid.begin(),avoid.end(),0);
            V k=0;
            for(V x:rows)if(left[x]&&!avoid[x]){
                ++k;if(witness)witness->push_back(x);
                for(V p:incidence[x])for(V y:v[p].hits)avoid[y]=1;
            }
            return k;
        };
        lower(by_size,&packing);
        List other;lower(required,&other);if(other.size()>packing.size())packing.swap(other);
        auto cover=[&](V id,List& path,List& trail){
            path.push_back(id);
            for(V a:v[id].hits)if(left[a]){left[a]=0;trail.push_back(a);}
        };
        auto undo=[&](List& trail,size_t start){
            while(trail.size()>start){left[trail.back()]=1;trail.pop_back();}
        };
        List trail;
        while(trail.size()<required.size()){
            V pick=UINT32_MAX,best=0;
            for(V id:maximal){
                V gain=0;
                for(V x:v[id].hits)gain+=left[x];
                if(gain>best||(gain&&gain==best&&price(v[id])<price(v[pick]))){best=gain;pick=id;}
            }
            if(!best)throw logic_error("incomplete greedy cover");
            cover(pick,solution,trail);
        }
        greedy=V(solution.size());
        undo(trail,0);
        if(greedy>packing.size()){
            List path;
            auto dfs=[&](auto&& self)->void{
                ++nodes;
                if(path.size()>=solution.size())return;
                if(trail.size()==required.size()){solution=path;return;}
                if(path.size()+lower(by_size,nullptr)>=solution.size())return;
                // Every feasible continuation must pick one of these.
                V x=UINT32_MAX;
                for(V a:required)if(left[a]){x=a;break;}
                if(x==UINT32_MAX)throw logic_error("missing live clause");
                vector<pair<V,V>> branch;
                for(V id:incidence[x]){
                    V gain=0;for(V a:v[id].hits)gain+=left[a];
                    branch.push_back({UINT32_MAX-gain,id});
                }
                sort(branch.begin(),branch.end());
                auto before=trail.size();
                for(auto [_,id]:branch){
                    cover(id,path,trail);self(self);path.pop_back();undo(trail,before);
                    if(solution.size()==packing.size())return;
                }
            };
            dfs(dfs);
        }
        if(solution.size()<packing.size())throw logic_error("cover below packing");
        fill(gone.begin(),gone.end(),0);
        for(V p:solution)for(V a:v[p].hits)gone[a]=1;
        if(find(gone.begin(),gone.end(),0)!=gone.end())throw logic_error("missing unreduced load");
        fill(gone.begin(),gone.end(),0);
        for(V a:packing)gone[a]=1;
        for(auto& p:v)if(eligible(p)){
            V k=0;for(V a:p.hits)k+=gone[a];
            if(k>1)throw logic_error("invalid packing");
        }
    }
    // Text export for independent optimum verification when the simple
    // packing does not certify the selected cardinality.
    void dump(ostream& o,const string& key)const{
        if(solution.size()==packing.size())return;
        vector<V> bit(n,UINT32_MAX);
        for(V i=0;i<required.size();++i)bit[required[i]]=i;
        o<<key<<','<<required.size()<<','<<maximal.size()<<','<<packing.size()<<','<<solution.size()<<',';
        for(V p:maximal){
            for(V x:choices[p].hits)if(bit[x]!=UINT32_MAX)o<<bit[x]<<'.';
            o<<'/';
        }
        o<<'\n';
    }
};
} // namespace lab::catalog
