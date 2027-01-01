#pragma once
#include "prefix.hpp"
namespace lab {
// Ordered first-L nearest vertices of the static graph, four bytes per
// item plus an escape for large differences. Original IDs are one-based.
// The last finite item may coincide with the L cutoff. A false negative
// certificate then costs a fallback, and never changes an answer.
struct DeltaMap{
    explicit DeltaMap(ArchiveLoad):n(0),length(0),shift(0),mask(0),escape(0){}
    V n,length,shift,mask,escape;
    vector<V> words,start,large;
    size_t extra_rows=0;
    double seconds=0;
    DeltaMap(const Graph& g,V length,V threads=1)
      :n(g.size()-1),length(length),shift(bit_width(n)),mask((1u<<min(shift,31u))-1),
        escape(UINT32_MAX>>min(shift,31u)){
        check(n&&shift<=30&&length&&threads&&threads<=64,"invalid packed prefix");
        check(uint64_t(n)*length<words.max_size(),"packed prefix too large");
        auto t=now();
        words.resize(size_t(n)*length);start.resize(size_t(n)+2);
        vector<vector<D>> spills(threads);vector<thread> jobs;
        vector<exception_ptr> errors(threads);
        auto worker=[&](V j){
            try{
                PrefixMap::Walk walk(n);
                auto& over=spills[j];
                for(V u=uint64_t(n)*j/threads;u<uint64_t(n)*(j+1)/threads;u++){
                    V z=0;D prev=0;auto w=words.data()+size_t(u)*length;
                    walk.run(g,u+1,nullptr,[&](uint64_t key,bool){
                        V v=V(key);D curr=key>>32,delta=curr-prev;
                        if(delta>=escape){delta=escape;over.push_back(curr);++start[u+2];}
                        w[z++]=(delta<<shift)|v;prev=curr;
                        return z<length;
                    });
                }
            }catch(...){errors[j]=current_exception();}
        };
        for(V j=1;j<threads;j++)jobs.emplace_back(worker,j);
        worker(0);for(auto& j:jobs)j.join();
        for(auto& e:errors)if(e)rethrow_exception(e);
        size_t cap=0;
        for(auto& data:spills)cap+=data.size();
        check(cap<UINT32_MAX,"too many escape entries");
        for(V x:start)extra_rows+=x>0;
        partial_sum(start.begin(),start.end(),start.begin());
        large.reserve(cap);
        for(auto& data:spills)large.insert(large.end(),data.begin(),data.end());
        if(start.back()!=cap)throw logic_error("escape offsets corrupted");
        seconds=now()-t;
    }
    size_t bytes()const{return sizeof(*this)+4*(words.capacity()+start.capacity()+large.capacity());}
};
struct DeltaRank{
    const DeltaMap& m;
    vector<uint64_t> live;
    size_t posts=0;
    DeltaRank(const DeltaMap& m,const vector<V>& objects):m(m),live((size_t(m.n)+64)/64){
        for(V x:objects)change('i',x);
    }
    void change(char op,V x){
        if(!x||x>m.n||(op!='i'&&op!='d'))throw invalid_argument("bad update");
        auto& b=live[x>>6];auto bit=1ull<<(x&63);
        if(bool(b&bit)==(op=='i'))throw logic_error("bad state transition");
        b^=bit;if(op=='i')++posts;else --posts;
    }
    size_t bytes()const{return sizeof(*this)+m.bytes()+8*live.capacity();}
    template<bool Extra>bool read(V q,V goal,V len,Answer& out)const{
        const V* list=m.words.data()+size_t(q-1)*m.length;
        auto t=m.start[q];V at=0;D d=0;
        for(V j=0;j<len;j++){
            V a=list[j];
            if(!a){out.resize(at);return true;}
            V x=a&m.mask;D delta=a>>m.shift;
            d+=delta;
            if constexpr(Extra)if(delta==m.escape)d=m.large[t++];
            out[at]={d,x};
            at+=(live[x>>6]>>(x&63))&1;
            if(at==goal)return true;
        }
        out.resize(at);return false;
    }
    bool attempt(V q,V k,Answer& out,V cap=UINT32_MAX)const{
        if(!q||q>m.n||!k)throw invalid_argument("bad query");
        V goal=min<size_t>(k,posts),len=min(cap,m.length);
        out.clear();
        if(!goal)return true;
        out.resize(min(goal,len));
        if(m.start[q]==m.start[q+1])return read<false>(q,goal,len,out);
        return read<true>(q,goal,len,out);
    }
};
} // namespace lab
