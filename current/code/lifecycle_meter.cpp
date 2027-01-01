// Link only in the independent space replica. No private source required.
// Observe requests, including arrays, over-aligned new and allocator rebound
// nodes. Count the user request before adding the accounting prefix.
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <new>
#include <cstdlib>
#include <cstring>
namespace {
using S=std::size_t;
using U=std::uint64_t;
using P=std::uintptr_t;
constinit std::atomic<U> live{0},blocks{0},created{0},large{0};
struct alignas(std::max_align_t) Tag{S n;P key;};
constexpr P salt=P(0xa72b3bd51c649e31ULL);
void* alloc(S n,S a){
    constexpr S M=alignof(Tag);
    if(a<M)a=M;
    if(a>(S(-1)>>1)||!a||(a&(a-1))||n>S(-1)-sizeof(Tag)-a)throw std::bad_alloc();
    S extra=a>M?a-1:0;
    auto raw=static_cast<unsigned char*>(std::malloc((n?n:1)+sizeof(Tag)+extra));
    if(!raw)throw std::bad_alloc();
    auto addr=(P(raw)+sizeof(Tag)+a-1)&~P(a-1);
    auto t=reinterpret_cast<Tag*>(addr-sizeof(Tag));
    ::new(t) Tag{n,P(raw)^P(n)^addr^salt};
    live.fetch_add(n,std::memory_order_relaxed);
    blocks.fetch_add(1,std::memory_order_relaxed);
    created.fetch_add(1,std::memory_order_relaxed);
    if(a>M)large.fetch_add(1,std::memory_order_relaxed);
    return reinterpret_cast<void*>(addr);
}
void release(void* v,S expect=S(-1),S a=alignof(Tag)) noexcept{
    if(!v)return;
    auto t=reinterpret_cast<Tag*>(P(v)-sizeof(Tag));
    auto n=t->n;auto addr=P(v);
    auto raw=t->key^P(n)^addr^salt;
    if((expect!=S(-1)&&expect!=n)||addr<sizeof(Tag)||raw>addr-sizeof(Tag)||
       addr-sizeof(Tag)-raw>=a||(addr&(a-1))||(raw&(alignof(Tag)-1)))std::abort();
    if(live.fetch_sub(n,std::memory_order_relaxed)<n||blocks.fetch_sub(1,std::memory_order_relaxed)==0)std::abort();
    std::free(reinterpret_cast<void*>(raw));
}
} // anonymous
extern "C" U life_meter(unsigned n){
    if(!n)return live.load();
    if(n==1)return blocks.load();
    if(n==2)return created.load();
    return large.load();
}
void* operator new(S n){return alloc(n,alignof(Tag));}
void* operator new[](S n){return alloc(n,alignof(Tag));}
void* operator new(S n,std::align_val_t a){return alloc(n,S(a));}
void* operator new[](S n,std::align_val_t a){return alloc(n,S(a));}
void operator delete(void*v) noexcept{release(v);}
void operator delete[](void*v) noexcept{release(v);}
void operator delete(void*v,S n) noexcept{release(v,n);}
void operator delete[](void*v,S n) noexcept{release(v,n);}
void operator delete(void*v,std::align_val_t a) noexcept{release(v,S(-1),S(a));}
void operator delete[](void*v,std::align_val_t a) noexcept{release(v,S(-1),S(a));}
void operator delete(void*v,S n,std::align_val_t a) noexcept{release(v,n,S(a));}
void operator delete[](void*v,S n,std::align_val_t a) noexcept{release(v,n,S(a));}
void* operator new(S n,const std::nothrow_t&) noexcept{try{return alloc(n,alignof(Tag));}catch(...){return nullptr;}}
void* operator new[](S n,const std::nothrow_t&) noexcept{try{return alloc(n,alignof(Tag));}catch(...){return nullptr;}}
void* operator new(S n,std::align_val_t a,const std::nothrow_t&) noexcept{try{return alloc(n,S(a));}catch(...){return nullptr;}}
void* operator new[](S n,std::align_val_t a,const std::nothrow_t&) noexcept{try{return alloc(n,S(a));}catch(...){return nullptr;}}
void operator delete(void*v,const std::nothrow_t&) noexcept{release(v);}
void operator delete[](void*v,const std::nothrow_t&) noexcept{release(v);}
void operator delete(void*v,std::align_val_t a,const std::nothrow_t&) noexcept{release(v,S(-1),S(a));}
void operator delete[](void*v,std::align_val_t a,const std::nothrow_t&) noexcept{release(v,S(-1),S(a));}
