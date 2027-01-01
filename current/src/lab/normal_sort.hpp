#pragma once
#include "small_sort.hpp"
namespace lab {
// 31-bit distance + 30-bit identifier + one high tag bit. The bit view of
// every key is a *positive finite normal* binary64. The order of those bit
// views equals integer order. No subtraction, conversion, or rounding.
namespace normal_detail {
#ifdef LAB_HAS_VSORT
#define LAB_NORMAL_FN __attribute__((target("avx2")))
using P=__m256d;
inline LAB_NORMAL_FN void sort2(P a,P b,P& low,P& high){
    auto h=_mm256_max_pd(a,b);
    low=_mm256_min_pd(a,b);high=h;
}
template<int mask>inline LAB_NORMAL_FN P mix(P a,P b){
    return _mm256_blend_pd(_mm256_min_pd(a,b),_mm256_max_pd(a,b),mask);
}
inline LAB_NORMAL_FN P near(P a){return mix<10>(a,_mm256_permute_pd(a,5));}
inline LAB_NORMAL_FN P far(P a){return mix<12>(a,_mm256_permute4x64_pd(a,0x4e));}
inline LAB_NORMAL_FN P middle(P a){return mix<4>(a,_mm256_permute4x64_pd(a,0xd8));}
template<unsigned N>inline LAB_NORMAL_FN void finish(P* a){
    if constexpr(N==1)*a=near(far(*a));
    else{
        for(unsigned i=0;i<N/2;++i)sort2(a[i],a[i+N/2],a[i],a[i+N/2]);
        finish<N/2>(a);finish<N/2>(a+N/2);
    }
}
template<unsigned N>inline LAB_NORMAL_FN void order(P* p){
    if constexpr(N==1)*p=middle(far(near(*p)));
    else{
        order<N/2>(p);order<N/2>(p+N/2);
        P upper[N/2];
        for(unsigned i=0;i<N/2;++i){
            auto a=_mm256_permute4x64_pd(p[N-i-1],0x1b);
            sort2(p[i],a,p[i],upper[i]);
        }
        for(unsigned i=0;i<N/2;++i)p[i+N/2]=upper[i];
        finish<N/2>(p);finish<N/2>(p+N/2);
    }
}
template<unsigned N>LAB_NORMAL_FN void sort(uint64_t* p){
    static_assert(numeric_limits<double>::is_iec559&&sizeof(double)==8&&has_single_bit(N)&&N>=4);
    P a[N/4];
    for(size_t i=0;i<N/4;++i)a[i]=_mm256_castsi256_pd(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(p+4*i)));
    order<N/4>(a);
    for(size_t i=0;i<N/4;++i)_mm256_storeu_si256(reinterpret_cast<__m256i*>(p+4*i),_mm256_castpd_si256(a[i]));
}
#undef LAB_NORMAL_FN
#endif
}
template<bool Normal>struct KeyOrder{
    using U=uint64_t;
    static constexpr V bits=Normal?30:32;
    static constexpr U base=Normal?(U(1)<<61):0;
    static constexpr U mask=(U(1)<<bits)-1;
    static constexpr U invalid=base|(U(INF)<<bits)|mask;
    static constexpr U pack(U dist,V id){return base|(dist<<bits)|id;}
    static constexpr V length(U value){return Normal?V(value>>bits)&INF:V(value>>bits);}
    static constexpr V id(U value){return V(value&mask);}
    template<unsigned N>static inline void sort(U* p){
#if defined(LAB_HAS_VSORT) && !defined(LAB_FORCE_INTEGER_SORT)
        if(network_available()){
            if constexpr(Normal)normal_detail::sort<N>(p);else sort_detail::run<N>(p);
            return;
        }
#endif
        std::sort(p,p+N);
    }
};
} // namespace lab
