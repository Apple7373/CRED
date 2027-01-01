#pragma once
#include "contact_cut.hpp"
#include "hierarchy.hpp"
namespace lab::contact {
// All choices affect only the permutation. Distances always go through
// the full weighted elimination in hierarchy.hpp, independently of pins.
struct Settings{
    V leaf=64,percent=35,attempts=1;
    bool metric=false,verify_both=false;
    CostModel price{};
};
struct History{
    size_t components=0,cuts=0,leaves=0,large_leaf=0,levels=0,requests=0,phases=0,
           removed=0,lb=0,old=0,total_conn=0,total_touch=0,nodes=0,arcs=0,skipped=0,
           matched=0,different=0,larger=0,strict=0,reference=0,optimized=0,all_bags=0;
    Cost side_storage=0,actual_storage=0;
    V min_pinned=100;
};
struct Order{
    vector<V> permutation;
    struct Bag{V root,contacts;};
    vector<Bag> expected;
    History log;
    void verify(const Hierarchy& h)const{
        for(auto z:expected)if(h.up.at(z.root).size()!=z.contacts)
            throw logic_error("wrong terminal bag cardinality");
    }
};
class Builder{
    static constexpr V none=UINT32_MAX;
    const Graph& road;
    Settings cfg;
    vector<V> where;
    Order result;
    struct Frame{
        Part g;vector<D> weight;
    };
    // Make an induced view. Every outside neighbor belongs to an ancestor
    // separator. Give these vertices a unique number within this frame.
    Frame induce(const vector<V>& list){
        Frame a;auto& g=a.g;g.n=list.size();
        vector<V> ext;g.start.resize(size_t(g.n)+1);
        size_t degree=0;
        for(V i=0;i<g.n;i++){where[list[i]]=i;degree+=road[list[i]].size();}
        if(degree>=none)throw length_error("too many arcs in active separator graph");
        g.neighbor.reserve(degree);
        if(cfg.metric)a.weight.reserve(degree);
        for(V i=0;i<g.n;i++){
            for(auto e:road[list[i]]){
                V& here=where[e.v];
                if(here==none){here=g.n+V(ext.size());ext.push_back(e.v);}
                g.neighbor.push_back(here);if(cfg.metric)a.weight.push_back(e.w);
            }
            g.start[i+1]=V(g.neighbor.size());
        }
        g.outside=V(ext.size());
        for(V v:list)where[v]=none;
        for(V v:ext)where[v]=none;
        return a;
    }
    // Distances inside the induced graph are only used to select terminals.
    static vector<Cost> lengths(const Frame& a,V s){
        auto& g=a.g;
        constexpr Cost unseen=numeric_limits<Cost>::max();
        vector<Cost> d(g.n,unseen);d[s]=0;
        if(a.weight.empty()){
            vector<V> q;q.reserve(g.n);q.push_back(s);
            for(size_t z=0;z<q.size();z++){
                V u=q[z];
                for(V j=g.start[u];j<g.start[u+1];j++){
                    V v=g.neighbor[j];
                    if(v<g.n&&d[v]==unseen){d[v]=d[u]+1;q.push_back(v);}
                }
            }
            if(q.size()!=g.n)throw logic_error("nonconnected component in order");
        }else{
            using E=pair<Cost,V>;
            priority_queue<E,vector<E>,greater<E>> q;q.emplace(0,s);
            while(!q.empty()){
                auto [w,u]=q.top();q.pop();if(d[u]!=w)continue;
                for(V j=g.start[u];j<g.start[u+1];j++){
                    V v=g.neighbor[j];Cost nd=w+a.weight[j];
                    if(v<g.n&&nd<d[v]){d[v]=nd;q.emplace(nd,v);}
                }
            }
        }
        return d;
    }
    static V farthest(const vector<Cost>& d){return V(max_element(d.begin(),d.end())-d.begin());}
    vector<Side> pins(const Part& g,const vector<Cost>& left,const vector<Cost>& right)const{
        V want=max(V(1),V(Cost(cfg.percent)*g.n/100));
        vector<V> ix(g.n);iota(ix.begin(),ix.end(),0);
        // Positive edge weights, n<=2^32-1 and w<2^31 imply the signed
        // difference between two simple-path lengths fits in int64_t.
        vector<int64_t> key(g.n);
        for(V v:ix)key[v]=int64_t(left[v])-int64_t(right[v]);
        auto less=[&](V u,V v){
            if(key[u]!=key[v])return key[u]<key[v];
            if(left[u]!=left[v])return left[u]<left[v];
            return u<v;
        };
        nth_element(ix.begin(),ix.begin()+want,ix.end(),less);
        vector<Side> p(g.n);
        for(V i=0;i<want;i++)p[ix[i]]=left_side;
        auto ok=[&](V v){
            for(V j=g.start[v];j<g.start[v+1];j++){
                V z=g.neighbor[j];if(z<g.n&&p[z]==left_side)return false;
            }
            return true;
        };
        auto first=ix.begin()+want;
        auto end=partition(first,ix.end(),ok);
        if(size_t(end-first)<want)return {};
        nth_element(first,end-want,end,less);
        for(auto it=end-want;it!=end;it++)p[*it]=right_side;
        return p;
    }
    // Exact, small, minimum-current-degree leaf with the older contacts
    // kept alive until after every internal vertex. A fill between two
    // external contacts cannot affect the internal degrees.
    void leaf(const Part& g,const vector<V>& ids){
        auto& h=result.log;++h.leaves;
        if(g.n>cfg.leaf)++h.large_leaf;
        if(g.n==1){result.permutation.push_back(ids.front());return;}
        if(g.n>128||uint64_t(g.n)*g.total()>32000000){
            auto copy=ids;
            sort(copy.begin(),copy.end(),[&](V u,V v){
                return pair{road[u].size(),u}<pair{road[v].size(),v};
            });
            result.permutation.insert(result.permutation.end(),copy.begin(),copy.end());
            return;
        }
        V words=1+(g.total()-1)/64;
        vector<uint64_t> mask(size_t(g.n)*words);
        auto row=[&](V v){return mask.data()+size_t(v)*words;};
        for(V v=0;v<g.n;v++)for(V i=g.start[v];i<g.start[v+1];i++){
            V u=g.neighbor[i];row(v)[u>>6]|=1ull<<(u&63);
        }
        vector<V> live(g.n);iota(live.begin(),live.end(),0);
        vector<V> loss(g.n);
        while(!live.empty()){
            V at=0;tuple<V,V,V> best{none,none,none};
            for(V j=0;j<live.size();j++){
                V x=live[j],deg=0;for(V w=0;w<words;w++)deg+=popcount(row(x)[w]);
                auto key=tuple{deg,loss[x],ids[x]};
                if(key<best){best=key;at=j;}
            }
            V x=live[at];live[at]=live.back();live.pop_back();
            result.permutation.push_back(ids[x]);
            for(V y:live)if((row(x)[y>>6]>>(y&63))&1){
                ++loss[y];
                for(V j=0;j<words;j++)row(y)[j]|=row(x)[j];
                row(y)[y>>6]&=~(1ull<<(y&63));row(y)[x>>6]&=~(1ull<<(x&63));
            }
        }
    }
    Split choose(const Frame& frame,V depth){
        auto& g=frame.g;
        auto& h=result.log;
        Split best;tuple<Cost,V,V> value{numeric_limits<Cost>::max(),none,none};
        V terminal=farthest(lengths(frame,0));
        vector<Cost> cover(g.n,numeric_limits<Cost>::max());
        for(V a=0;a<cfg.attempts;a++){
            auto l=lengths(frame,terminal);
            V other=farthest(l);auto r=lengths(frame,other);
            auto p=pins(g,l,r);
            if(a+1<cfg.attempts){
                for(V v=0;v<g.n;v++)cover[v]=min({cover[v],l[v],r[v]});
                terminal=farthest(cover);
            }
            if(p.empty()){++h.skipped;continue;}
            const V want=V(count(p.begin(),p.end(),left_side));
            h.min_pinned=min(h.min_pinned,V(100ull*want/g.n));
            auto outcome=solve(g,p,cfg.price);
            auto& x=outcome.pick;
            if(!x.removed||x.left<want||x.right<want)throw logic_error("invalid balanced child");
            ++h.requests;h.phases+=outcome.phases;h.nodes+=outcome.nodes;h.arcs+=outcome.arcs;
            if(cfg.verify_both){
                auto b=solve(g,p,{1,0,0}).pick;
                Cost baseline=cfg.price.score(b.removed,b.lb,b.rb);
                if(x.removed<b.removed||baseline<x.value)throw logic_error("invalid objective comparison");
                h.matched++;h.different+=x.side!=b.side;
                h.larger+=x.removed>b.removed;h.strict+=x.value<baseline;
                h.reference+=baseline;h.optimized+=x.value;
            }
            auto score=tuple{x.value,x.gap(),x.removed};
            if(score<value){value=score;best=move(x);}
        }
        return best;
    }
    void process(vector<V> ids,V depth){
        auto& h=result.log;
        h.levels=max(h.levels,size_t(depth+1));
        const V n=ids.size();
        Frame frame=induce(ids);
        auto& g=frame.g;V count=g.outside;
        h.all_bags+=count;
        Split z;
        if(n>cfg.leaf&&depth<96)z=choose(frame,depth);
        if(z.side.empty())leaf(g,ids);
        else{
            ++h.cuts;h.removed+=z.removed;h.lb+=z.lb+z.rb;h.old+=z.old_left+z.old_right;
            h.side_storage+=Cost(z.left)*z.lb+Cost(z.right)*z.rb;
            vector<V> sep;sep.reserve(z.removed);
            vector<vector<V>> groups;
            vector<V> queue;
            for(V v=0;v<n;v++){
                if(z.side[v]==3)continue;
                if(!z.side[v]){sep.push_back(ids[v]);continue;}
                Side color=z.side[v];queue.clear();queue.push_back(v);z.side[v]=3;
                auto& y=groups.emplace_back();
                for(V i=0;i<queue.size();i++){
                    V u=queue[i];y.push_back(ids[u]);
                    for(V j=g.start[u];j<g.start[u+1];j++){
                        V w=g.neighbor[j];
                        if(w<n&&z.side[w]==color){queue.push_back(w);z.side[w]=3;}
                    }
                }
            }
            ++h.total_conn;h.total_touch+=groups.size();
            vector<V>().swap(ids);vector<Side>().swap(z.side);frame=Frame{};
            for(auto& group:groups){
                size_t size=group.size();
                process(move(group),depth+1);
                h.actual_storage+=Cost(size)*result.expected.back().contacts;
            }
            sort(sep.begin(),sep.end());
            result.permutation.insert(result.permutation.end(),sep.begin(),sep.end());
        }
        result.expected.push_back({result.permutation.back(),count});
    }
public:
    Builder(const Graph& g,Settings p):road(g),cfg(p),where(g.size(),none){
        check(!g.empty()&&g.size()<=UINT32_MAX&&cfg.percent>=10&&cfg.percent<=48&&cfg.leaf>=2&&cfg.attempts>=1&&cfg.attempts<=16,
              "invalid contact order configuration");
    }
    Order make(){
        const V n=road.size()-1;
        vector<Side> seen(n+1);
        result.permutation.reserve(n);
        for(V x=1;x<=n;x++)if(!seen[x]){
            ++result.log.components;
            vector<V> a{x};seen[x]=1;
            for(V j=0;j<a.size();j++)for(auto e:road[a[j]])if(!seen[e.v]){
                seen[e.v]=1;a.push_back(e.v);
            }
            process(move(a),0);
        }
        check(result.log.cuts+result.log.leaves==result.expected.size()&&
              result.log.actual_storage<=result.log.side_storage&&result.permutation.size()==n,
              "contact order metadata inconsistent");
        return move(result);
    }
};
inline Order build(const Graph& g,Settings p={}){return Builder(g,p).make();}
} // namespace lab::contact
