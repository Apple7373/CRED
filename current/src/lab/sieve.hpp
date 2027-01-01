#pragma once
// A direct compiler for the minimum unrestricted-upward-hub cover.
// Intersect active hub columns using two contact extrema. Identify
// forced witnesses first, then revisit only ties missed by forced terms.
#include "obligation_cover.hpp"
#ifdef __AVX2__
#include <immintrin.h>
#endif
namespace lab::sieve{
using obligations::U;
using obligations::J;
using obligations::Option;
struct Metrics{
    U boundary=0,columns=0,stored=0,slots=0,src=0,lookups=0,pairs=0,proposals=0,single=0,most=0;
    U cells=0,tests=0,rows=0,values=0,points=0,unique=0,tied=0,forced=0,left=0,ambiguous=0,secondary=0;
    double prepare=0,compile=0;
};
struct Frame{
    vector<V> ids;
    vector<D> data,minimum,room;
    V block=0;
    const D* operator[](V x)const{return data.data()+size_t(x)*block;}
};
struct Candidate{V a,b;D cost;};
struct Sieve:obligations::Install{
    struct Ref{V zone,idx;D offset,minimum;};
    struct Score {const D *x,*y;D cost,minimum;};
    struct Tie{V x,y;D d;};
    const vector<D>& limit;
    vector<Frame> frames;
    vector<vector<Ref>> in;
    vector<vector<Candidate>> queue;
    vector<Score> active;
    vector<Tie> ties;
    vector<D> best;
    vector<V> who;
    vector<char> forced;
    vector<V> mandatory;
    Metrics log;
    Sieve(const Core& c,Factor& t,const FarMap& f,const vector<D>& demand)
        :Install(t,f),limit(demand),frames(m.cells.size()),in(f.in.size()),queue(frames.size()){
        check(demand.size()==m.node.size(),"wrong rank shape");
        double start=now();
        for(V x=1;x<c.g.size();++x){
            V zone=m.node[x].cell;
            for(auto e:c.g[x])if(m.node[e.v].cell!=zone){
                frames[zone].ids.push_back(x);++log.boundary;break;
            }
        }
        for(V b=1;b<frames.size();++b){
            auto& r=frames[b];if(r.ids.empty())continue;
            auto& p=f.plans[b];
            V n=PortalMap::limit(p.count+p.ends.size());
            r.block=(V(r.ids.size())+7)&~7u;
            r.data.assign(size_t(n)*r.block,INF);
            r.minimum.resize(n,INF);r.room.resize(n,INF);
            log.columns+=n;log.stored+=U(n)*r.ids.size();log.slots+=r.data.size();
            for(V i=0;i<n;++i){
                auto a=r.data.data()+size_t(i)*r.block;
                for(V k=0;k<r.ids.size();++k){
                    V x=r.ids[k];D cap=min(limit[x],INF-1);
                    D v=p.apply(i,m.arm.data()+m.node[x].arm);a[k]=v;
                    r.minimum[i]=min(r.minimum[i],v);
                    if(v<=cap&&(r.room[i]==INF||r.room[i]<cap-v))r.room[i]=cap-v;
                }
            }
            for(auto z:f.out[b]){
                D low=r.minimum[z.idx]+z.base;
                if(low<INF)in[z.other].push_back({b,z.idx,z.base,low});
            }
        }
        for(auto& v:in)sort(v.begin(),v.end(),[](Ref a,Ref b){return tie(a.minimum,a.zone)<tie(b.minimum,b.zone);});
        log.prepare=now()-start;
    }
    // One pass over destination columns. Ties are exact, including the
    // last allowed distance. Keys and comparisons are unsigned throughout.
    template<bool Vector>void improve(const D* r,V n,D cost,V id){
        if constexpr(Vector){
#ifdef __AVX2__
            auto x=_mm256_set1_epi32(cost),code=_mm256_set1_epi32(id);
            for(V p=0;p<n;p+=8){
                auto old=_mm256_loadu_si256((const __m256i*)(best.data()+p));
                auto prev=_mm256_loadu_si256((const __m256i*)(who.data()+p));
                auto z=_mm256_add_epi32(x,_mm256_loadu_si256((const __m256i*)(r+p)));
                auto val=_mm256_min_epu32(old,z);
                auto keep=_mm256_cmpeq_epi32(val,old),use=_mm256_cmpeq_epi32(val,z);
                auto witness=_mm256_blendv_epi8(prev,_mm256_andnot_si256(keep,code),use);
                _mm256_storeu_si256((__m256i*)(best.data()+p),val);
                _mm256_storeu_si256((__m256i*)(who.data()+p),witness);
            }
            return;
#endif
        }
        for(V j=0;j<n;++j){
            D z=cost+r[j];
            if(z<best[j]){best[j]=z;who[j]=id;}
            else if(z==best[j])who[j]=0;
        }
    }
    template<bool Vector>vector<V> choose(V dst,ostream* proof){
        auto& x=frames[src];auto& y=frames[dst];auto& z=queue[dst];
        ++log.pairs;log.most=max(log.most,U(z.size()));
        if(z.size()==1){++log.single;++log.forced;++count.packing;++count.kept;return {0};}
        active.clear();ties.clear();mandatory.clear();
        for(auto c:z)active.push_back({x[c.a],y[c.b],c.cost,y.minimum[c.b]});
        best.resize(y.block);who.resize(y.block);forced.assign(z.size(),0);
        log.cells+=U(x.ids.size())*y.ids.size();
        log.tests+=U(x.ids.size())*z.size();
        for(V i=0;i<x.ids.size();++i){
            D end=min(limit[x.ids[i]],INF-1)+1;
            fill(best.begin(),best.end(),end);fill(who.begin(),who.end(),0);
            bool touched=false;
            for(V k=0;k<z.size();++k){
                auto& u=active[k];U base=U(u.x[i])+u.cost;
                if(base+u.minimum>=end)continue;
                touched=true;++log.rows;log.values+=y.ids.size();
                improve<Vector>(u.y,y.block,D(base),k+1);
            }
            if(!touched)continue;
            for(V j=0;j<y.ids.size();++j)if(best[j]<end){
                ++log.points;
                if(V h=who[j]){
                    ++log.unique;
                    if(!forced[h-1]){forced[h-1]=1;mandatory.push_back(h-1);}
                }else{ties.push_back({i,j,best[j]});++log.tied;}
            }
        }
        log.forced+=mandatory.size();count.packing+=mandatory.size();count.kept+=mandatory.size();
        if(ties.empty())return mandatory;
        vector<Option> options;
        V remaining=0;
        for(auto v:ties){
            auto equal=[&](V k){
                auto e=active[k];
                return U(e.cost)+e.x[v.x]+e.y[v.y]==v.d;
            };
            bool found=false;
            for(V j:mandatory)if(equal(j)){found=true;break;}
            if(found)continue;
            if(options.empty()){
                options.reserve(z.size());
                for(auto e:z)options.push_back({e.a,e.b,e.cost,{}});
            }
            V n=0;
            for(V k=0;k<active.size();++k)if(equal(k)){
                options[k].hits.push_back(remaining);++n;
            }
            check(n>1,"invalid unforced tie");
            ++remaining;
        }
        if(remaining){
            log.left+=remaining;++log.ambiguous;
            auto chosen=solve(dst,options,remaining,proof);
            log.secondary+=chosen.size();mandatory.insert(mandatory.end(),chosen.begin(),chosen.end());
        }
        return mandatory;
    }
    template<bool Vector=true>Transfer::Row produce(V source,ostream* proof=nullptr){
        double begin=now();
        src=source;auto& x=frames[src];changed.clear();
        Transfer::Row row;
        if(x.ids.empty())return row;
        for(auto a:far.out[src]){
            D room=x.room[a.idx];
            if(room==INF||room<a.base)continue;
            ++log.src;room-=a.base;
            for(auto e:in[a.other]){
                if(e.minimum>room)break;
                ++log.lookups;
                if(e.zone==src)continue;
                auto& v=queue[e.zone];
                if(v.empty())changed.push_back(e.zone);
                v.push_back({a.idx,e.idx,a.base+e.offset});++log.proposals;
            }
        }
        row.targets.reserve(changed.size());
        for(V dst:changed){
            auto chosen=choose<Vector>(dst,proof);auto& z=queue[dst];
            check(!chosen.empty(),"required region not covered");
            D d=INF;
            for(V j:chosen){
                auto e=z[j];d=min(d,e.cost);
                row.pairs.push_back({e.cost,pick(src,e.a),pick(dst,e.b)});
            }
            row.targets.push_back({dst,d,PortalMap::limit(row.pairs.size())});
            z.clear();
        }
        log.compile+=now()-begin;return row;
    }
};
} // namespace lab::sieve
