#pragma once
#include "bucket_cache.hpp"
#include "delta_rank.hpp"
namespace lab {
// Recommended latency-oriented combination. All geometric tables and
// query ranks can be shared across separately updated object sets.
// The only authoritative membership is the regional common refinement.
// The optional extra bit per vertex is synchronized by change().
struct FastMap{
    const LiftMaps& store;
    CommonAncestors ancestors;
    unique_ptr<DeltaMap> ordered;
    FastMap(const Graph& g,const LiftMaps& s,V length=640,V workers=1):store(s),ancestors(*s.maps.front()){
        if(length)ordered=make_unique<DeltaMap>(g,length,workers);
    }
};
struct FastIndex{
    BucketIndex regions;
    unique_ptr<DeltaRank> shortlist;
    size_t posts;
    struct Stats{size_t calls=0,tried=0,accepted=0;} stats;
    explicit FastIndex(const Core& c,const FastMap& f,const vector<V>& objects,bool network=true)
      :regions(c,f.store,objects,&f.ancestors),posts(objects.size()){
        // 32 candidates for k=20, 64 for k=40. Portable std::sort if
        // AVX2 is absent. Set network=false for the scalar comparison.
        regions.select=network?5:0;
        if(f.ordered)shortlist=make_unique<DeltaRank>(*f.ordered,objects);
    }
    bool use_prefix(V k)const{
        return shortlist&&double(posts)*shortlist->m.length>=1.25*double(k)*shortlist->m.n;
    }
    void prepare(V k){
        if(!k)throw invalid_argument("positive k required");
        for(V j=0;j<regions.s.maps.size();j++)regions.init(j);
        if(!use_prefix(k))regions.warm(regions.choose(k));
    }
    void change(char op,V v){
        regions.change(op,v);if(shortlist)shortlist->change(op,v);
        posts=regions.posts;
    }
    template<bool Track=false>Answer ask(V q,V k){
        if(!q||q>=regions.c.id.size()||!k)throw invalid_argument("bad query");
        if constexpr(Track)++stats.calls;
        if(!posts)return {};
        if(use_prefix(k)){
            if constexpr(Track)++stats.tried;
            Answer a;
            if(shortlist->attempt(q,k,a)){
                if constexpr(Track)++stats.accepted;
                return a;
            }
        }
        return regions.ask<Track>(q,k);
    }
    size_t bytes()const{
        return regions.bytes()+sizeof(*this)-sizeof(regions)+(shortlist?shortlist->bytes():0)
            +sizeof(FastMap)-sizeof(CommonAncestors);
    }
};
} // namespace lab
