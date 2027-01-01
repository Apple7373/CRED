#pragma once
#include "obligations.hpp"
#include "catalog_cover.hpp"
namespace lab::obligations {
using catalog::Option;
// One fixed candidate is one common upward witness, with the two
// unrestricted (uncapped) functions already defined by the remote map.
struct Cost {
    U targets=0,common=0,feasible=0,checks=0,equalities=0,preferred=0;
    U samples=0,packing=0,kept=0,hard=0,nodes=0,linear=0,max_set=0,atoms=0;
    U extra=0,patterns=0,columns=0,raw=0,existing=0,emitted=0;
    double match_s=0,choose_s=0,install_s=0;
};
struct Dictionary {
    const PortalMap& m;
    const FarMap& far;
    vector<D> mu;
    vector<V> location;
    V src=0;
    Cost count;
    explicit Dictionary(const PortalMap& m,const FarMap& far)
        :m(m),far(far),mu(m.node.size()),location(far.in.size(),UINT32_MAX){
        for(V x=1;x<m.node.size();++x){
            auto& z=m.node[x];V n=m.cells[z.cell].port.size();
            if(n)mu[x]=*min_element(m.arm.data()+z.arm,m.arm.data()+z.arm+n);
        }
    }
    void set(V s){
        if(src==s)return;
        if(src)for(auto z:far.out[src])location[z.other]=UINT32_MAX;
        src=s;V j=0;
        for(auto z:far.out[src])location[z.other]=j++;
    }
    static V atoms(const FarMap::Plan& p,V i){
        if(i<p.count)return 1;
        i-=p.count;
        return p.ends[i]-(i?p.ends[i-1]:0);
    }
    // demands contains only pairs with origins in src and endpoints in dst.
    vector<Option> options(V dst,span<const Term> demands){
        if(!src||!dst||src==dst||demands.empty())throw invalid_argument("bad demand group");
        double start=now();
        ++count.targets;
        count.samples+=demands.size();
        count.max_set=max(count.max_set,U(demands.size()));
        auto& left=far.plans[src];auto& right=far.plans[dst];
        D farthest=0;
        for(auto z:demands){
            if(z.d<mu[z.a]+mu[z.b])throw logic_error("portal lower bound broken");
            farthest=max(farthest,z.d-mu[z.a]-mu[z.b]);
        }
        vector<Option> options;
        for(auto t:far.out[dst]){
            if(t.base>farthest)break;
            V at=location[t.other];if(at==UINT32_MAX)continue;
            ++count.common;
            auto s=far.out[src][at];D d=s.base+t.base;
            if(d>farthest)continue;
            ++count.feasible;
            Option option{s.idx,t.idx,J(d),{}};
            for(V j=0;j<demands.size();++j){
                auto v=demands[j];
                if(U(d)+mu[v.a]+mu[v.b]>v.d)continue;
                auto a=m.arm.data()+m.node[v.a].arm;
                auto b=m.arm.data()+m.node[v.b].arm;
                U proposed=U(d)+left.apply(s.idx,a)+right.apply(t.idx,b);++count.checks;
                if(proposed<v.d)throw logic_error("hub shorter than a mandatory walk");
                if(proposed==v.d){option.hits.push_back(j);++count.equalities;}
            }
            if(!option.hits.empty())options.push_back(move(option));
        }
        count.preferred+=options.size();count.match_s+=now()-start;
        return options;
    }
    // Solve the exact cover objective (minimum number of formulas),
    // with deterministic reduced-column preferences only for tie breaks.
    vector<V> solve(V dst,const vector<Option>& opts,V count0,ostream* proof=nullptr){
        double t=now();
        auto price=[&](const Option& o){
            return atoms(far.plans[src],o.left)+atoms(far.plans[dst],o.right);
        };
        catalog::Cover solver(opts,count0,[](const auto&){return true;},price);
        count.packing+=solver.packing.size();count.kept+=solver.solution.size();count.nodes+=solver.nodes;
        count.linear+=solver.solution.size()==1;
        count.hard+=solver.solution.size()!=solver.packing.size();
        for(V i:solver.solution)count.atoms+=price(opts[i]);
        if(proof)solver.dump(*proof,to_string(src)+"-"+to_string(dst));
        count.choose_s+=now()-t;return move(solver.solution);
    }
};
struct Install:Dictionary {
    Factor& table;
    vector<vector<V>> assigned;
    vector<vector<Term>> groups;
    vector<V> changed;
    // Existing composed columns are reused if normalized atoms coincide.
    vector<map<vector<Hit>,V>> names;
    explicit Install(Factor& t,const FarMap& f)
        :Dictionary(t.map,f),table(t),assigned(m.cells.size()),groups(assigned.size()),names(assigned.size()){
        check(t.symbolic_bytes&&!t.runs&&!t.guarded,"need a symbolic nonvirtual factor table");
        for(V i=1;i<assigned.size();++i){
            assigned[i].resize(far.plans[i].ends.size(),UINT32_MAX);
            auto& z=t.book[i];V first=0;auto h=m.cells[i].port.size();
            for(V j=0;j<z.ends.size();++j){
                vector<Hit> key;
                for(;first<z.ends[j];++first)key.emplace_back(z.atoms[first].delta,z.atoms[first].port);
                names[i].emplace(move(key),V(h+j));
            }
        }
    }
    uint16_t pick(V cell,V code){
        auto& t=table.book[cell];auto& plan=far.plans[cell];
        if(code<plan.count){++count.raw;return uint16_t(code);}
        V id=code-plan.count;auto& dest=assigned[cell].at(id);
        if(dest==UINT32_MAX){
            vector<Hit> key;
            for(V j=id?plan.ends[id-1]:0;j<plan.ends[id];++j){
                auto a=plan.terms[j];key.emplace_back(a.w,a.port);
            }
            auto [it,put]=names[cell].try_emplace(key,V(plan.count+t.ends.size()));
            dest=it->second;
            if(put){
                for(auto [d,i]:key)t.atoms.push_back({i,d});
                t.ends.push_back(PortalMap::limit(t.atoms.size()));
                ++count.patterns;
                table.words+=m.cells[cell].size;
                count.extra+=m.cells[cell].size;
            }else ++count.existing;
        }
        if(dest>UINT16_MAX)throw overflow_error("too many hub columns");
        ++count.columns;return uint16_t(dest);
    }
    Transfer::Row make(V source,span<const Term> requests,ostream* proof=nullptr){
        set(source);changed.clear();
        for(auto z:requests){
            V b=m.node[z.b].cell;
            if(groups[b].empty())changed.push_back(b);
            groups[b].push_back(z);
        }
        Transfer::Row row;row.stop=INF;
        for(V dst:changed){
            auto& points=groups[dst];auto opts=options(dst,points);
            auto solution=solve(dst,opts,V(points.size()),proof);
            double t=now();
            D minimum=INF;
            for(V j:solution){
                auto& o=opts[j];D d=D(o.offset);
                minimum=min(minimum,d);
                row.pairs.push_back({d,pick(source,o.left),pick(dst,o.right)});
            }
            check(minimum<INF,"unserved contact");
            row.targets.push_back({dst,minimum,PortalMap::limit(row.pairs.size())});
            count.install_s+=now()-t;
            points.clear();
        }
        return row;
    }
    // Tighten all term floors without truncating an accepted term.
    // Lower the unconditional gate to zero after sorting. The exact gate
    // used hereafter is installed independently before any online read.
    void seal(const Core& c){
        for(auto& r:table.rows)r.stop=INF;
        Floors profile;
        profile.apply(table,c.g);
        count.emitted=table.pairs;
        for(V b=1;b<table.rows.size();++b)if(!m.cells[b].port.empty())table.rows[b].stop=0;
        for(auto& z:table.book){z.atoms.shrink_to_fit();z.ends.shrink_to_fit();}
        table.symbolic_bytes=sizeof(table.book)+table.book.capacity()*sizeof(Factor::Plan);
        for(auto& z:table.book)table.symbolic_bytes+=z.atoms.capacity()*sizeof(Factor::Plan::Atom)+z.ends.capacity()*4;
    }
};
} // namespace lab::obligations
