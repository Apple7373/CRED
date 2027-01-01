#pragma once
// Use the low bits for the destination index and the high bits for a
// downward-rounded lower bound in units selected for each source row.
#include <cstdint>
#include <stdexcept>
namespace lab::broad {
struct Entry {
    using U=std::uint64_t;
    using V=std::uint32_t;
    U packed=0;
    static constexpr V cell_bits=18,offset_bits=13,cut_bits=12;
    static constexpr V maxcell=(1u<<cell_bits)-1,maxoff=(1u<<offset_bits)-1,maxcut=(1u<<cut_bits)-1;
    static_assert(cell_bits+2*offset_bits+8+cut_bits==64);
    Entry(V d,V i,V j,V code,V lower){
        if(!d||d>maxcell||i>maxoff||j>maxoff||code>255||lower>maxcut)
            throw std::overflow_error("regional descriptor width");
        packed=U(d)|(U(i)<<18)|(U(j)<<31)|(U(code)<<44)|(U(lower)<<52);
    }
    V cell()const{return V(packed)&maxcell;}
    V a()const{return (packed>>18)&maxoff;}
    V b()const{return (packed>>31)&maxoff;}
    V code()const{return (packed>>44)&255;}
    V floor()const{return packed>>52;}
};
static_assert(sizeof(Entry)==8);
} // namespace lab::broad
