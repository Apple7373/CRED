#pragma once
#include "lift.hpp"
namespace lab {
// A scale of 1024 and a budget of 192 reproduce the four-level study.
// Coincident widths (tiny inputs) need just the larger budget.
inline vector<LiftMaps::Setting> four_scales(V scale=1024,V budget=192){
    check(scale&&scale<=UINT32_MAX/4,"invalid central width");
    V large=min<uint64_t>(UINT32_MAX,uint64_t(budget)*4/3);
    vector<LiftMaps::Setting> all{{scale*4,large},{scale,budget},
        {max(1u,scale/4),min(budget,80u)},{max(1u,scale/16),min(budget,48u)}};
    all.erase(unique(all.begin(),all.end(),[](auto a,auto b){return a.first==b.first;}),all.end());
    return all;
}
} // namespace lab
