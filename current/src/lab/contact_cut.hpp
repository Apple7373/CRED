#pragma once
// A separator whose cost includes each distinct contact in each child,
// even if that contact is a vertex of a much older separator.
#include "base.hpp"
namespace lab::contact {
using Cost=uint64_t;
using Side=uint8_t;
constexpr Side free_side=0,left_side=1,right_side=2;
struct CostModel{
    V remove=2,left=1,right=1;
    Cost score(size_t s,size_t l,size_t r)const{
        return Cost(remove)*s+Cost(left)*l+Cost(right)*r;
    }
};
// A connected or disconnected induced graph on [0,n), with contacts
// [n,n+outside). Every internal adjacency is given in both directions.
// No adjacency lists are needed for external vertices.
struct Part {
    V n=0,outside=0;
    vector<V> start,neighbor;
    V total()const{return n+outside;}
    void validate()const{
        check(n&&uint64_t(n)+outside<=UINT32_MAX&&start.size()==size_t(n)+1,
              "invalid contact graph size");
        check(!start[0]&&start[n]==neighbor.size()&&is_sorted(start.begin(),start.end()),"invalid contact CSR");
        for(V v:neighbor)if(v>=total())throw out_of_range("contact vertex");
    }
};
struct Split {
    vector<Side> side;
    V left=0,right=0,removed=0,lb=0,rb=0,old_left=0,old_right=0;
    Cost value=0;
    V gap()const{return max(left,right)-min(left,right);}
};
inline Split inspect(const Part& g,const vector<Side>& pins,CostModel price,vector<Side> side){
    Split a;
    if(side.size()!=g.n||pins.size()!=g.n)throw invalid_argument("contact labeling length");
    vector<Side> seen(g.total());
    for(V u=0;u<g.n;u++){
        Side s=side[u];if(s>right_side||(pins[u]&&pins[u]!=s))throw invalid_argument("contact pins");
        a.left+=s==left_side;a.right+=s==right_side;a.removed+=s==free_side;
        if(!s)continue;
        for(V j=g.start[u];j<g.start[u+1];j++){
            V v=g.neighbor[j];
            if(v<g.n&&side[v]){if(s!=side[v])throw logic_error("unseparated edge");continue;}
            seen[v]|=s;
        }
    }
    for(V x=0;x<g.total();x++){
        a.lb+=bool(seen[x]&left_side);a.rb+=bool(seen[x]&right_side);
        if(x>=g.n){a.old_left+=bool(seen[x]&left_side);a.old_right+=bool(seen[x]&right_side);}
    }
    a.value=price.score(a.removed,a.lb,a.rb);a.side=move(side);return a;
}

// Compact integral max flow. Source and sink are contracted pins. The
// blocking-flow search uses explicit stacks to handle long road corridors.
struct Network{
    static constexpr V source=0,sink=1,none=UINT32_MAX;
    struct Arc{V to,next;Cost residual;};
    vector<V> head,dist,queue,iter,path;
    vector<Arc> arcs;
    V phases=0;
    Network():head(2,none){}
    V vertex(){
        if(head.size()>=none)throw length_error("contact network vertex capacity");
        head.push_back(none);return V(head.size()-1);
    }
    void add(V a,V b,Cost cap){
        if(a==b||b==source||a==sink||!cap)return;
        if(arcs.size()>=none-1)throw length_error("contact network arc capacity");
        V j=arcs.size();arcs.push_back({b,head[a],cap});arcs.push_back({a,head[b],0});
        head[a]=j;head[b]=j+1;
    }
    bool layer(){
        dist.assign(head.size(),none);dist[0]=0;queue.clear();queue.push_back(0);
        for(size_t pos=0;pos<queue.size();pos++){
            V v=queue[pos];
            if(dist[v]>=dist[1])break;
            for(V j=head[v];j!=none;j=arcs[j].next){
                const Arc& a=arcs[j];
                if(a.residual&&dist[a.to]==none){
                    dist[a.to]=dist[v]+1;queue.push_back(a.to);
                }
            }
        }
        return dist[1]!=none;
    }
    Cost run(Cost forbid){
        Cost sum=0;
        while(layer()){
            ++phases;
            iter=head;path.clear();
            V u=source;
            while(true){
                if(u==sink){
                    Cost push=forbid;
                    for(V j:path)push=min(push,arcs[j].residual);
                    if(!push||push>=forbid-sum)throw invalid_argument("crossing fixed terminal sets");
                    sum+=push;
                    size_t first=path.size();
                    for(size_t p=0;p<path.size();p++){
                        V j=path[p];arcs[j].residual-=push;arcs[j^1].residual+=push;
                        if(!arcs[j].residual)first=min(first,p);
                    }
                    if(first==path.size())throw logic_error("no saturated contact arc");
                    V here=path[first];u=arcs[here^1].to;
                    path.resize(first);iter[u]=arcs[here].next;
                    continue;
                }
                V& j=iter[u];
                while(j!=none&&!(arcs[j].residual&&dist[arcs[j].to]==dist[u]+1))j=arcs[j].next;
                if(j!=none){path.push_back(j);u=arcs[j].to;continue;}
                if(u==source)break;
                dist[u]=none;
                V previous=path.back();path.pop_back();
                u=arcs[previous^1].to;iter[u]=arcs[previous].next;
            }
        }
        return sum;
    }
    // Extremal minimum cuts. Reverse reachability is complemented.
    vector<Side> reach(bool reverse){
        V start=reverse?sink:source;
        vector<Side> src(head.size(),Side(reverse));
        queue.clear();queue.push_back(start);src[start]=Side(!reverse);
        for(size_t pos=0;pos<queue.size();pos++){
            V v=queue[pos];
            for(V j=head[v];j!=none;j=arcs[j].next){
                V w=arcs[j].to;
                if(arcs[j^V(reverse)].residual&&src[w]==reverse){
                    src[w]=!reverse;queue.push_back(w);
                }
            }
        }
        if(!src[source]||src[sink])throw logic_error("nonterminal cut");
        return src;
    }
};
struct Solution{
    Split pick,other;
    Cost flow=0;
    size_t nodes=0,arcs=0;
    V phases=0;
};
inline Solution solve(const Part& g,const vector<Side>& pins,CostModel w={}){
    g.validate();
    check(pins.size()==g.n,"wrong pin set");
    V n=g.n,z=g.total();
    // One larger than an upper bound for every feasible tripartition.
    __uint128_t upper=__uint128_t(w.remove)*n+(__uint128_t(w.left)+w.right)*z+1;
    if(upper>numeric_limits<Cost>::max())throw overflow_error("separator capacity");
    Cost inf=Cost(upper);
    Network f;
    vector<V> a(n),b(n),x(w.left?z:0),y(w.right?z:0);
    V count=0;
    for(Side s:pins){if(s>right_side)throw invalid_argument("invalid side");count+=!s;}
    f.head.reserve(2+size_t(2)*count+(size_t(count)+g.outside)*(bool(w.left)+bool(w.right)));
    f.arcs.reserve(size_t(2)*(size_t(count)*(w.left||w.right?13:5)+g.outside*3));
    for(V u=0;u<n;u++){
        if(pins[u])a[u]=b[u]=pins[u]==left_side?0:1;
        else{
            a[u]=f.vertex();b[u]=f.vertex();
            f.add(a[u],b[u],inf);
            f.add(b[u],a[u],w.remove);
        }
    }
    // A fixed vertex has no cost of its own. Next to a surviving vertex
    // of the opposite color it would already violate a hard arc.
    for(V v=0;v<z;v++)if(v>=n||!pins[v]){
        if(w.left){x[v]=f.vertex();f.add(x[v],v<n?a[v]:1,w.left);}
        if(w.right){y[v]=f.vertex();f.add(v<n?b[v]:0,y[v],w.right);}
    }
    for(V u=0;u<n;u++)for(V j=g.start[u];j<g.start[u+1];j++){
        V v=g.neighbor[j];
        if(v<n){
            if(u==v)continue;
            f.add(a[u],b[v],inf);
            if(pins[v])continue;
        }
        if(w.left)f.add(a[u],x[v],inf);
        if(w.right)f.add(y[v],b[u],inf);
    }
    Solution sol;
    sol.flow=f.run(inf);
    sol.nodes=f.head.size();sol.arcs=f.arcs.size()/2;sol.phases=f.phases;
    auto recover=[&](const vector<Side>& src){
        vector<Side> s(n);
        for(V u=0;u<n;u++){
            if(src[a[u]]&&!src[b[u]])throw logic_error("inconsistent contact cut");
            s[u]=src[a[u]]?left_side:!src[b[u]]?right_side:free_side;
        }
        auto t=inspect(g,pins,w,move(s));
        if(t.value!=sol.flow)throw logic_error("contact cut disagrees with primal");
        return t;
    };
    sol.pick=recover(f.reach(false));sol.other=recover(f.reach(true));
    auto key=[](const Split& v){return tuple(v.gap(),v.removed,v.lb+uint64_t(v.rb));};
    if(key(sol.pick)>key(sol.other))swap(sol.pick,sol.other);
    return sol;
}
} // namespace lab::contact
