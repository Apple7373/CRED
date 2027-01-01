#pragma once
#include "base.hpp"
namespace lab::lineage {
using U=uint64_t;
constexpr V adjacent=UINT32_MAX; // RMQ plus adjacent local rows
template<class T>inline T bits(const D* base){
    T x;memcpy(&x,base,sizeof(x));return x;
}
// Every real node, including the low root, leaves a stop bit. Artificial
// binary nodes introduced by a code leave none. The AND is essential in
// the case where a padded ancestor string equals a descendant string.
template<class T>inline V joined(const D* a,const D* b,V words){
    T diff=bits<T>(a)^bits<T>(b);
    T common=bits<T>(a+words)&bits<T>(b+words);
    return V(popcount(common&((diff&(-diff))-T(1))));
}
inline V shared(const D* a,const D* b,V words){
    if(words==1)return joined<V>(a,b,1);
    if constexpr(endian::native==endian::little)
        if(words==2)return joined<U>(a,b,2);
    V result=0;
    for(V i=0;i<words;++i){
        result+=joined<V>(a+i,b+i,words);
        if(a[i]!=b[i])break;
    }
    return result;
}
inline D span(const D* a,const D* b,V ports,V common){
    D best=INF;
    a-=common;b-=common;
    size_t length=size_t(common)+ports;
    for(size_t z=0;z<length;++z)best=min(best,a[z]+b[z]);
    return best;
}
} // namespace lab::lineage
