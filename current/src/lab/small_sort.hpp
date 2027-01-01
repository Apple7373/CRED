#pragma once
#include "base.hpp"
// The natural (distance,original-ID) key uses at most 63 bits. Therefore
// signed comparisons have exactly the desired order on [0,INT64_MAX].
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
namespace lab::sort_detail {
#define LAB_VECTOR __attribute__((target("avx2")))
using Vec=__m256i;
inline LAB_VECTOR void pairwise(Vec a,Vec b,Vec& lo,Vec& hi){
    Vec swap=_mm256_cmpgt_epi64(a,b);
    lo=_mm256_blendv_epi8(a,b,swap);
    hi=_mm256_blendv_epi8(b,a,swap);
}
template<int shuffle,bool a,bool b,bool c,bool d>
inline LAB_VECTOR Vec lanes(Vec x){
    auto y=_mm256_permute4x64_epi64(x,shuffle);
    auto cmp=_mm256_cmpgt_epi64(x,y);
    return _mm256_blendv_epi8(x,y,_mm256_xor_si256(cmp,_mm256_set_epi64x(-int(d),-int(c),-int(b),-int(a))));
}
inline LAB_VECTOR Vec near(Vec x){return lanes<_MM_SHUFFLE(2,3,0,1),0,1,0,1>(x);}
inline LAB_VECTOR Vec far(Vec x){return lanes<_MM_SHUFFLE(1,0,3,2),0,0,1,1>(x);}
inline LAB_VECTOR Vec middle(Vec x){return lanes<_MM_SHUFFLE(3,1,2,0),0,0,1,0>(x);}
template<unsigned N>inline LAB_VECTOR void finish(Vec* p){
    if constexpr(N==1)*p=near(far(*p));
    else{
        for(unsigned j=0;j<N/2;j++)pairwise(p[j],p[j+N/2],p[j],p[j+N/2]);
        finish<N/2>(p);finish<N/2>(p+N/2);
    }
}
template<unsigned N>inline LAB_VECTOR void network(Vec* p){
    if constexpr(N==1)*p=middle(far(near(*p)));
    else{
        network<N/2>(p);network<N/2>(p+N/2);
        Vec hi[N/2];
        for(unsigned j=0;j<N/2;j++){
            Vec r=_mm256_permute4x64_epi64(p[N-1-j],_MM_SHUFFLE(0,1,2,3));
            pairwise(p[j],r,p[j],hi[j]);
        }
        for(unsigned j=0;j<N/2;j++)p[N/2+j]=hi[j];
        finish<N/2>(p);finish<N/2>(p+N/2);
    }
}
template<unsigned Size>LAB_VECTOR void run(uint64_t* data){
    Vec a[Size/4];
    for(unsigned i=0;i<Size/4;i++)a[i]=_mm256_loadu_si256(reinterpret_cast<const Vec*>(data+4*i));
    network<Size/4>(a);
    for(unsigned i=0;i<Size/4;i++)_mm256_storeu_si256(reinterpret_cast<Vec*>(data+4*i),a[i]);
}
#undef LAB_VECTOR
} // namespace lab::sort_detail
#define LAB_HAS_VSORT 1
#endif
namespace lab {
inline bool network_available(){
#ifdef LAB_HAS_VSORT
    return __builtin_cpu_supports("avx2");
#else
    return false;
#endif
}
inline void sort_packed(vector<uint64_t>& a){
#ifdef LAB_HAS_VSORT
    if(a.size()<=128&&a.size()>1&&network_available()){
        auto n=a.size();a.resize(max<size_t>(4,bit_ceil(n)),uint64_t(INT64_MAX));
        switch(a.size()){
            case 4:sort_detail::run<4>(a.data());break;
            case 8:sort_detail::run<8>(a.data());break;
            case 16:sort_detail::run<16>(a.data());break;
            case 32:sort_detail::run<32>(a.data());break;
            case 64:sort_detail::run<64>(a.data());break;
            case 128:sort_detail::run<128>(a.data());break;
        }
        a.resize(n);return;
    }
#endif
    sort(a.begin(),a.end());
}
} // namespace lab
