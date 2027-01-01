#pragma once
#include "relay.hpp"
namespace lab::relay {
enum class Policy { heap, ball, all, scalar };
struct Context{
    Policy policy;
    unique_ptr<Network> network;
    explicit Context(const PortalMap& m,Policy p):policy(p){
        if(p!=Policy::heap)network=make_unique<Network>(m);
    }
};
struct Executor{
    Policy policy;
    unique_ptr<Compiler> wave;
    unique_ptr<Transfer::Builder> heap;
    vector<vector<Transfer::Term>>& found;
    vector<vector<Transfer::Builder::Witness>>& peak;
    Executor(const PortalMap& m,const Context& c)
       :policy(c.policy),wave(c.network?make_unique<Compiler>(*c.network,policy!=Policy::all):nullptr),
       heap(wave?nullptr:make_unique<Transfer::Builder>(m)),found(wave?wave->found:heap->found),
       peak(wave?wave->peaklist:heap->peak){}
    template<bool Trace>void construct(V src,Transfer::Row& out,V cap){
        if(heap)heap->construct<Trace>(src,out,cap);
        else if(policy==Policy::scalar)wave->construct<Trace,false>(src,out,cap);
        else wave->construct<Trace>(src,out,cap);
    }
};
} // namespace lab::relay
