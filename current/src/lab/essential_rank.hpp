#pragma once
#include <algorithm>
#include <cstdint>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <vector>
// Minimum number of unrestricted additive terms for a closed row radius.
// Costs are stored relative to the radius. A demand has nonpositive cost,
// the other entries share the positive sentinel 1. A change of units lets
// the same integer code certify the continuous strict-inequality problem.
namespace essential {
using I=std::int64_t;
using V=std::uint32_t;
using U=std::uint64_t;
using Edge=std::pair<V,V>;
using List=std::vector<V>;
inline void need(bool ok,const char* s){if(!ok)throw std::logic_error(s);}
struct Factor{
    std::vector<I> u,v;
    I at(V i,V j)const{return u[i]+v[j];}
};
struct Matrix{
    V n,m;
    std::vector<I> a;
    Matrix(V rows,V cols):n(rows),m(cols),a(size_t(n)*m,1){
        need(n&&m&&n<=4096&&m<=4096,"unsupported rectangle");
    }
    I get(V i,V j)const{return a[size_t(i)*m+j];}
    I& at(V i,V j){return a[size_t(i)*m+j];}
    bool required(V i,V j)const{return get(i,j)<=0;}
    Matrix strict()const{
        Matrix d=*this;
        for(auto& x:d.a){
            need(x>=-I(UINT32_MAX)&&x<=1,"radius difference outside integer domain");
            if(x<0)x*=n;
        }
        return d;
    }
    I pressure(Edge e,Edge p)const{
        auto [i,j]=e;auto [r,s]=p;
        return std::max<I>(0,get(i,s)+get(r,j)-get(i,j)-get(r,s));
    }
    I slack(Edge e,Edge f)const{
        I v=0;
        for(V k=0;k<n;++k)for(V l=0;l<m;++l)
            v=std::max(v,pressure(f,{k,l})-pressure(e,{k,l}));
        return v;
    }
    // One extremal saturated factor attaining the largest possible slack
    // at f subject to being tight at e. Used only in independent tests.
    Factor witness(Edge e,Edge f)const{
        auto [i,j]=e;
        I best=-1;Edge p{};
        for(V k=0;k<n;++k)for(V l=0;l<m;++l){
            I value=pressure(f,{k,l})-pressure(e,{k,l});
            if(value>best){best=value;p={k,l};}
        }
        auto [k,l]=p;
        I large=10;
        for(I v:a)large=std::max(large,4*(v>0?v:-v)+10);
        Factor out{std::vector<I>(n,large),std::vector<I>(m,large)};
        auto& u=out.u;auto& v=out.v;
        u[i]=0;u[k]=get(k,j)-get(i,j);
        v[j]=get(i,j);v[l]=std::max(get(i,l),get(k,l)-u[k]);
        saturate(out);
        need(out.at(i,j)==get(i,j)&&out.at(f.first,f.second)==get(f.first,f.second)+best,"wrong slack witness");
        return out;
    }
    void saturate(Factor& p)const{
        auto& u=p.u;auto& v=p.v;
        for(V j=0;j<m;++j){
            v[j]=get(0,j)-u[0];
            for(V i=1;i<n;++i)v[j]=std::max(v[j],get(i,j)-u[i]);
        }
        for(V i=0;i<n;++i){
            u[i]=get(i,0)-v[0];
            for(V j=1;j<m;++j)u[i]=std::max(u[i],get(i,j)-v[j]);
        }
    }
    bool canonical(const Factor& f)const{
        std::vector<char> rows(n),cols(m);
        for(V i=0;i<n;++i)for(V j=0;j<m;++j){
            I z=f.at(i,j)-get(i,j);
            if(z<0)return false;
            if(!z)rows[i]=cols[j]=1;
        }
        return std::count(rows.begin(),rows.end(),1)==n&&std::count(cols.begin(),cols.end(),1)==m;
    }
    // Eliminate all strict same-line implications in parallel. If e and f
    // lie on different rows AND columns and e implies f, at least one
    // cross position is required; every such cross position implies f.
    // Thus after quotienting translated rows/columns no separate cross
    // comparison is needed. Do not remove the non-required constraints.
    std::vector<Edge> basis()const{
        List row(n),col(m);
        std::iota(row.begin(),row.end(),0);std::iota(col.begin(),col.end(),0);
        std::vector<unsigned char> keep(a.size());
        for(size_t t=0;t<a.size();++t)keep[t]=a[t]<=0;
        auto pass=[&](auto transpose,List& index){
            constexpr bool tr=decltype(transpose)::value;
            V height=tr?m:n,width=tr?n:m;
            auto id=[&](V i,V j){return tr?size_t(j)*m+i:size_t(i)*m+j;};
            for(V i=0;i<height;++i)for(V r=i+1;r<height;++r){
                I low=a[id(r,0)]-a[id(i,0)],high=low;
                for(V j=1;j<width;++j){
                    I v=a[id(r,j)]-a[id(i,j)];
                    low=std::min(low,v);high=std::max(high,v);
                }
                if(low==high){index[r]=std::min(index[r],index[i]);continue;}
                auto drop=[&](V b,V c){
                    // Check every required pair in the translation class.
                    // If the strict dominator itself was already removed,
                    // its implication remains valid by transitivity.
                    for(V j=0;j<width;++j){
                        auto p=id(b,j),q=id(c,j);
                        if(a[p]>0||a[q]>0)continue;
                        I v=a[q]-a[p];
                        if(v==high)keep[q]=0;
                        if(v==low)keep[p]=0;
                    }
                };
                drop(i,r);
            }
        };
        pass(std::false_type{},row);pass(std::true_type{},col);
        std::vector<Edge> chosen;
        std::vector<unsigned char> marked(a.size());
        for(V i=0;i<n;++i)for(V j=0;j<m;++j)
            if(required(i,j)&&!keep[size_t(i)*m+j])marked[size_t(row[i])*m+col[j]]=1;
        for(V i=0;i<n;++i)for(V j=0;j<m;++j)if(keep[size_t(i)*m+j]){
            auto k=size_t(row[i])*m+col[j];
            if(!marked[k]){chosen.emplace_back(i,j);marked[k]=1;}
        }
        return chosen;
    }
};
// Work only on the irredundant equalities. Each selected position has a
// row variable u; all inequalities between two selected coordinates are
// necessary and sufficient. Extending a solution to remaining rows uses
// two independent maxima over the original, not the projected, matrix.
using Cover=std::vector<List>;
struct Model{
    const Matrix& k;
    std::vector<Edge> e;
    V n;
    std::vector<I> w;
    std::vector<List> adj;
    explicit Model(const Matrix& a):Model(a,a.basis()){}
    Model(const Matrix& a,const std::vector<Edge>& required)
       :k(a),e(required),n(e.size()),w(size_t(n)*n),adj(n){
        for(V p=0;p<n;++p){
            auto [i,j]=e[p];need(k.required(i,j),"not a demand");
            for(V q=0;q<n;++q){
                auto [r,s]=e[q];
                w[size_t(p)*n+q]=k.get(r,j)-k.get(i,j);
                if(k.pressure(e[p],e[q]))adj[p].push_back(q);
            }
        }
    }
    I step(V from,V to)const{return w[size_t(from)*n+to];}
    bool conflict(V i,V j)const{return step(i,j)+step(j,i)>0;}
    bool fits(const List& part,Factor* out=nullptr)const{
        size_t len=part.size();
        if(!len)return !out;
        if(!out&&len<=2)return len==1||!conflict(part[0],part[1]);
        std::vector<I> u(len);
        for(size_t round=0;round<len;++round){
            bool change=false;
            for(V p=0;p<len;++p)for(V q=0;q<len;++q){
                I bound=u[p]+step(part[p],part[q]);
                if(u[q]<bound){u[q]=bound;change=true;}
            }
            if(change)continue;
            if(out){
                out->u.assign(k.n,0);out->v.resize(k.m);
                for(V j=0;j<k.m;++j){
                    I h=std::numeric_limits<I>::min();
                    for(V p=0;p<len;++p)h=std::max(h,k.get(e[part[p]].first,j)-u[p]);
                    out->v[j]=h;
                }
                for(V i=0;i<k.n;++i){
                    I h=std::numeric_limits<I>::min();
                    for(V j=0;j<k.m;++j)h=std::max(h,k.get(i,j)-out->v[j]);
                    out->u[i]=h;
                }
                for(auto p:part){
                    auto [i,j]=e[p];need(out->at(i,j)==k.get(i,j),"extension lost equality");
                }
            }
            return true;
        }
        return false;
    }
    std::vector<Factor> expand(const Cover& cover)const{
        std::vector<Factor> out;
        std::vector<unsigned char> marked(n);
        for(auto& part:cover){
            auto& f=out.emplace_back();need(fits(part,&f)&&k.canonical(f),"upper certificate");
            for(auto x:part){need(!marked[x],"repeated representative");marked[x]=1;}
        }
        need(std::count(marked.begin(),marked.end(),1)==n,"unassigned representative");
        for(V i=0;i<k.n;++i)for(V j=0;j<k.m;++j)if(k.required(i,j)){
            bool tight=false;
            for(auto& f:out)if(f.at(i,j)==k.get(i,j)){tight=true;break;}
            need(tight,"missed required equality");
        }
        return out;
    }
};
struct Search{
    const Model& a;
    List clique;
    V lower=0,greedy=0;
    U nodes=0,limit,extensions=0,cycles=0,clique_nodes=0;
    bool stopped=false;
    Cover upper;
    List bydegree;
    explicit Search(const Model& problem,U budget=200000):a(problem),limit(budget),bydegree(a.n){
        if(!a.n)return;
        std::iota(bydegree.begin(),bydegree.end(),0);
        std::stable_sort(bydegree.begin(),bydegree.end(),[&](V x,V y){return a.adj[x].size()>a.adj[y].size();});
        for(V v:bydegree){
            bool ok=true;for(V q:clique)if(!a.conflict(q,v)){ok=false;break;}
            if(ok)clique.push_back(v);
        }
        lower=clique.size();
        if(lower==a.n){for(auto v:clique)upper.push_back({v});greedy=lower;return;}
        // One greedy extension, then a bounded search for actual lower
        // certificates. Do not promote a timed-out decision to a proof.
        search<true,false>(a.n,upper);
        for(bool row:{true,false}){
            Cover h(row?a.k.n:a.k.m);
            for(V p=0;p<a.n;++p)h[row?a.e[p].first:a.e[p].second].push_back(p);
            std::erase_if(h,[](const auto& v){return v.empty();});
            if(h.size()<upper.size())upper=std::move(h);
        }
        greedy=upper.size();
        if(lower<upper.size()){
            List cur;
            find(cur,bydegree);
            lower=clique.size();
        }
        while(lower<upper.size()){
            Cover better;
            if(search<false,false>(lower,better)){upper=std::move(better);break;}
            if(stopped)break;
            ++lower;
        }
        need(lower<=upper.size()&&clique.size()<=lower&&lower,"rank sandwich");
    }
    void find(List& q,const List& candidates){
        if(++clique_nodes>4096||clique.size()>=upper.size())return;
        for(V j=0;j<candidates.size();++j){
            if(q.size()+candidates.size()-j<=clique.size())break;
            V v=candidates[j];q.push_back(v);
            if(q.size()>clique.size())clique=q;
            if(clique.size()<upper.size()){
                List next;
                for(V t=j+1;t<candidates.size();++t)if(a.conflict(v,candidates[t]))next.push_back(candidates[t]);
                find(q,next);
            }
            q.pop_back();
            if(clique.size()>=upper.size()||clique_nodes>4096)return;
        }
    }
    template<bool Greedy,bool Pairs>bool search(V cap,Cover& result){
        if(cap<clique.size())return false;
        List paint(a.n,UINT32_MAX),mark(cap,UINT32_MAX);
        Cover bins(cap);
        for(V i=0;i<clique.size();++i){
            paint[clique[i]]=i;
            bins[i].push_back(clique[i]);
        }
        U generation=0;
        auto dfs=[&](auto&& self,V assigned,V used)->bool{
            if(assigned==a.n){bins.resize(used);result=std::move(bins);return true;}
            if constexpr(!Greedy)if(nodes++>=limit){stopped=true;return false;}
            V chosen=a.n,degree=0;
            for(V x:bydegree)if(paint[x]==UINT32_MAX){
                V sat=0;
                if(++generation==UINT32_MAX){std::fill(mark.begin(),mark.end(),UINT32_MAX);generation=1;}
                for(V u:a.adj[x]){
                    V color=paint[u];
                    if(color!=UINT32_MAX&&mark[color]!=generation){mark[color]=V(generation);++sat;}
                }
                if(sat>=cap)return false;
                if(chosen==a.n||sat>degree){chosen=x;degree=sat;}
            }
            for(V i=0;i<std::min(cap,used+1);++i){
                auto& bin=bins[i];
                bool compatible=true;
                for(V y:bin)if(a.conflict(y,chosen)){compatible=false;break;}
                if(!compatible)continue;
                bin.push_back(chosen);++extensions;
                if(Pairs||bin.size()<=2||a.fits(bin)){
                    paint[chosen]=i;
                    if(self(self,assigned+1,std::max(used,i+1)))return true;
                    paint[chosen]=UINT32_MAX;
                    if(stopped||Greedy)return false;
                }else ++cycles;
                bin.pop_back();
            }
            return false;
        };
        return dfs(dfs,clique.size(),clique.size());
    }
};
} // namespace essential
