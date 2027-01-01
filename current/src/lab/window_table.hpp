#pragma once
#include "flow_columns.hpp"
#include "window_codec.hpp"
// Cross-region rows use separate size_t-indexed storage. The standard
// local and inverse paths still see ordinary lineage rows and shifts.
namespace lab::window {
using U=uint64_t;
using List=vector<V>;
using Slice=window_pack::Slice;
using Entry=window_codec::Entry;
using Map=obligations::Map;
struct Geometry{
    unique_ptr<Map> store;
    unique_ptr<FastMap> fast;
    unique_ptr<residence::Plan> plan;
    double raw_s=0,freeze_s=0;
    Geometry(const Hierarchy& tree,const Core& c,V width){
        auto t=now();store=make_unique<Map>(tree,c.g,width);raw_s=now()-t;
    }
    void finish(const Graph& g){
        if(fast)throw logic_error("already frozen");
        auto t=now();
        store->frozen();lineage::expand(*store,lineage::Method::minimax);
        fast=make_unique<FastMap>(g,*store,0);plan=make_unique<residence::Plan>(*store);
        freeze_s=now()-t;
    }
};
struct Table{
    struct Handle{
        V start=0,width=0,roll=0,n=0,words=0,prefix=0;
    };
    struct Point{U index;D mu,gate;};
    struct Stats{
        U fixed=0,stored=0,unique=0,bound=0,adjacency=0,mandatory=0,gain=0,closed=0,gap=0;
        U base=0,bytes=0,padded=0,bits=0,physical=0,moved=0,shaved=0;
        U floors=0,loss=0,clipped=0,cuts=0,finite=0,values=0,short4=0,single=0,irregular=0;
        V longest=0,maxpos=0,maxerr=0,maxroll=0,largest=0;
        double place_s=0,entry_s=0,expand_s=0,bind_s=0;
    } stat;
    shared_ptr<Geometry> geom;
    vector<Point> point;
    vector<Handle> handles;
    vector<Entry> entries;
    vector<D> tape;
    V B,rounds;
    bool bound=false;
    Table(shared_ptr<Geometry> g,const flow_columns::Columns& src,V bytes,V iterations)
      :geom(move(g)),B(bytes),rounds(iterations){
        if(geom->fast||B<3||B>4||rounds>4)throw invalid_argument("invalid window table");
        auto t=now();
        auto& m=*geom->store->maps.at(0);
        check(m.cells.size()==src.cells.size(),"inconsistent crossing catalog");
        vector<List> axes(m.cells.size());handles.resize(m.cells.size());
        vector<array<Slice,2>> pos(src.groups.size());
        U words=0;
        auto& s=stat;
        for(V b=1;b<m.cells.size();++b){
            auto& w=src.cells[b];auto& handle=handles[b];
            auto& axis=axes[b];vector<List> requests;
            requests.reserve(w.incident.size());
            for(V i:w.incident)requests.push_back(src.groups[i].hubs);
            auto save=[&](V j,Slice slice){
                V i=w.incident[j];pos[i][src.groups[i].b==b]=slice;
            };
            if(rounds){
                window_pack::Packing p(requests,rounds);
                s.fixed+=p.fixed;s.unique+=p.unique;s.bound+=p.bound;
                s.adjacency+=p.adjacency;s.mandatory+=p.mandatory;
                s.gain+=p.tape.size()<p.fixed;s.closed+=p.tape.size()==p.bound;
                s.gap+=p.tape.size()-p.bound;
                for(V h:p.tape)axis.push_back(w.slot(h));
                for(V j=0;j<w.incident.size();++j)save(j,p.place[j]);
                s.base+=U(m.cells[b].size)*p.fixed;
            }else{
                monotone::Packing p(requests);
                s.fixed+=p.tape.size();s.unique+=w.hubs.size();
                for(V h:p.tape)axis.push_back(w.slot(h));
                for(V j=0;j<w.incident.size();++j)save(j,{p.offset[j],{0,1,2,3}});
                s.base+=U(m.cells[b].size)*p.tape.size();
            }
            V n=axis.size();handle.n=n;
            handle.words=n?(B*n+15+3)/4:0;
            auto size=m.cells[b].size;
            words+=U(size)*handle.words;
            s.stored+=n;s.physical+=U(size)*n;s.largest=max(s.largest,n);
        }
        s.bytes=B*s.physical;s.padded=words*4;
        check(words<=SIZE_MAX/4,"score rows too large");
        auto mid=now();s.place_s=mid-t;
        entries.reserve(src.groups.size());
        for(V b=1;b<m.cells.size();++b){
            auto& w=src.cells[b];auto& handle=handles[b];
            handle.start=PortalMap::limit(entries.size());handle.width=w.forward.size();
            if(!handle.width)continue;
            D maxlow=src.groups[w.forward.back()].lower;
            V roll=handle.roll=max(19u,V(bit_width(maxlow)))-19;
            s.maxroll=max(s.maxroll,roll);
            V last=0;
            for(V i:w.forward){
                auto& p=pos[i];auto& arc=src.groups[i];V n=arc.hubs.size();
                V code=window_codec::encode(p[0],p[1],n);
                V low=arc.lower>>roll,loss=arc.lower-(low<<roll);
                if(low<last||window_codec::length(code)!=n||arc.a!=b)throw logic_error("illegal window");
                last=low;
                entries.emplace_back(arc.b,p[0].start,p[1].start,code,low);
                s.loss+=loss;s.floors+=loss!=0;s.maxerr=max(s.maxerr,loss);
                s.short4+=n<=4;s.single+=n==1;
                if(n<=4){
                    auto& z=window_pack::patterns().table[code];
                    for(V j=0;j<n;++j)if(z.a[j]!=j||z.b[j]!=j){++s.irregular;break;}
                }
                s.maxpos=max({s.maxpos,p[0].start,p[1].start});
            }
        }
        check(entries.size()==src.groups.size(),"unreachable entry");
        auto lay=now();s.entry_s=lay-mid;
        tape.resize(words);point.resize(m.node.size());
        List at,row;U next=0;
        for(V x=1;x<m.node.size();++x){
            V b=m.node[x].cell;
            auto [mu,gate]=src.cells[b].row(m,x,at,row);
            if(B==3&&gate>window_codec::K){
                ++s.cuts;gate=window_codec::K;
            }
            point[x]={next,mu,gate};
            if(!handles[b].words)continue;
            auto dest=reinterpret_cast<uint8_t*>(tape.data()+next);
            for(V id:axes[b]){
                auto a=row[id];
                if(a<INF)++s.finite;
                D v=min(INF,D(mu+a));
                if(B==3){s.clipped+=v>=window_codec::K;window_codec::write<3>(dest,v);}
                else window_codec::write<4>(dest,v);
                dest+=B;
            }
            next+=handles[b].words;
        }
        check(next==words,"inconsistent window allocation");
        s.values=next;s.expand_s=now()-lay;
    }
    // At insertion only, place the compressed row after the ordinary
    // local tail. Round by whole words so both pointers are valid and
    // offset multiplication costs no more than a single scaled add.
    void attach(){
        if(!geom->plan||bound)throw logic_error("unprepared window geometry");
        auto start=now();auto& plan=*geom->plan;
        for(V b=1;b<handles.size();++b){
            auto& h=handles[b];auto& shape=plan.shape[b];
            h.prefix=h.n?((shape.tail+B-1)/B)*B:shape.tail;
            stat.longest=max(stat.longest,shape.depth+h.prefix+h.words);
        }
        for(auto& e:entries){
            auto& dest=handles[e.cell()];
            V pos=dest.prefix/B*4+e.b();
            e=Entry(e.cell(),e.a(),pos,e.code(),e.floor());
            stat.maxpos=max(stat.maxpos,pos);
        }
        stat.bind_s=now()-start;bound=true;
    }
    size_t extra()const{
        return sizeof(*this)+sizeof(Geometry)+point.capacity()*sizeof(Point)+entries.capacity()*sizeof(Entry)
            +handles.capacity()*sizeof(Handle)+tape.capacity()*sizeof(D);
    }
};
template<V Bytes,bool One=false,V Ahead=6>struct Reader:staging::Index{
    static_assert(Bytes==3||Bytes==4);
    const Table& layout;
    struct Job{Item z;const uint8_t* left;uint16_t slot,code;};
    Reader(const Core& c,const Table& t,const List& ids)
      :staging::Index(c,*t.geom->fast,*t.geom->plan,{},residence::Mode::slab,true),layout(t){
        check(t.bound&&Bytes==t.B,"corrupt reader geometry");
        heap.bins.resize(residence::Slab::index(t.stat.longest)+1);
        dummy.resize(max(1u,t.stat.longest));
        for(V z=1;z<head.size();++z)refresh(z);
        for(V id=1;id<address.size();++id){
            auto& a=address[id];auto& p=t.point[a.x];auto& h=t.handles[a.cell[0]];
            a.cell[1]=a.shift+p.mu;a.cell[2]=min(INF,a.shift+p.gate);a.cell[3]=h.start;
            a.arm[1]=V(p.index);a.arm[2]=V(p.index>>32);a.arm[3]=h.words;
            a.pos[1]=h.width;a.pos[2]=h.roll;a.pos[3]=h.prefix;
        }
        for(V id:ids)change('i',id);
    }
    size_t bytes()const{
        return sizeof(*this)-sizeof(staging::Index)+staging::Index::bytes()+layout.extra();
    }
    const D* source(const Address& a)const{
        return layout.tape.empty()?dummy.data():layout.tape.data()+(U(a.arm[1])|(U(a.arm[2])<<32));
    }
    void change(char op,V id){
        if(!id||id>=address.size()||(op!='i'&&op!='d'))throw invalid_argument("bad window update");
        auto& a=address[id];V b=a.cell[0];
        if((op=='i')==bool(a.pos[0]))throw logic_error("bad window transition");
        auto& h=tier[0].cell[b];V L=a.local_depth,w=L+a.pos[3]+a.arm[3];
        if(op=='i'){
            const D* local=maps.maps[0]->arm.data()+a.arm[0];
            D* p=heap.take(w)+L;
            copy_n(local-L,L+plan.shape[b].tail,p-L);
            if(a.arm[3])copy_n(source(a),a.arm[3],p+a.pos[3]);
            written+=L+plan.shape[b].tail+a.arm[3];++copies;++in_use;
            PackedTier::change(op,id);
            h.item(a.pos[0]).vec=p;
        }else{
            auto p=h.item(a.pos[0]).vec;
            heap.give(w,const_cast<D*>(p-L));--in_use;
            PackedTier::change(op,id);
        }
        refresh(b);
    }
    template<V N,bool Track,V Batch>bool eval(V q,V k,Answer& out){
        auto& x=address[q];auto& map=*maps.maps[0];
        V home=x.cell[0],end=x.pos[1],roll=x.pos[2];U start=x.cell[1],gate=x.cell[2];
        auto local=map.arm.data()+x.arm[0];
        auto src=reinterpret_cast<const uint8_t*>(source(x));
        auto links=end?layout.entries.data()+x.cell[3]:nullptr;
        for(V j=0;j<min(40u,end);j+=8)__builtin_prefetch(links+j,0,2);
        for(V j=0;j<min(80u,x.arm[3]);j+=16)__builtin_prefetch(src+4*j,0,2);
        __builtin_prefetch(local,0,2);
        if constexpr(Ahead)for(V j=0;j<min(Ahead+4u,end);++j){
            auto h=links[j];__builtin_prefetch(src+Bytes*h.a(),0,2);__builtin_prefetch(&head[h.cell()],0,2);
        }
        using Key=KeyOrder<true>;
        alignas(64) U best[N];V count=0;D upper=D(gate);bool ready=false;
        auto reduce=[&](){
            fill(best+count,best+N,Key::invalid);Key::sort<N>(best);
            if(count>=k){count=k;upper=Key::length(best[k-1]);}
            ready=true;
        };
        auto put=[&](V id,U dist){
            if(dist>upper||dist>=gate)return;
            U key=Key::pack(dist,id);
            if(ready){
                if(key>=best[k-1])return;
                V u=k-1;while(u&&best[u-1]>key){best[u]=best[u-1];--u;}
                best[u]=key;upper=Key::length(best[k-1]);
            }else{
                best[count++]=key;if(count==N)reduce();
            }
        };
        auto& cell=tier[0].cell[home];
        if constexpr(Track){++log.reads;log.live+=cell.n;log.local+=cell.n;}
        for(V j=1;j<=cell.n;++j){
            auto& it=cell.item(j);put(it.id,inside(0,q,local,it));
        }
        alignas(64) Job jobs[Batch+2];V used=0;
        auto consume=[&](){
            if constexpr(Track){++stats.groups;stats.committed+=used;}
            for(V j=0;j<used;++j){
                auto it=jobs[j];auto z=it.z;
                auto raw=window_codec::score<Bytes,One>(it.left,reinterpret_cast<const uint8_t*>(z.vec)+Bytes*it.slot,it.code);
                if constexpr(Track){
                    ++log.visits;log.terms+=window_codec::length(it.code);
                    log.resident+=z.vec!=map.arm.data()+address[z.id].arm[0];
                }
                put(z.id,U(raw)+x.shift+z.shift);
            }
            used=0;
        };
        for(V i=0;i<end;++i){
            auto link=links[i];U lower=start+(link.floor()<<roll);
            if(lower>upper)break;
            if constexpr(Ahead)if(i+Ahead<end){
                auto y=links[i+Ahead];__builtin_prefetch(&head[y.cell()],0,2);
                __builtin_prefetch(src+Bytes*y.a(),0,2);
            }
            const auto& h=head[link.cell()];uint16_t code=uint16_t(link.code());
            if constexpr(Track){
                ++log.reads;log.live+=h.n;stats.empty+=!h.n;stats.overflow+=h.n>3;stats.candidates+=h.n;
            }
            auto offer=[&](V p,const Item& z){
                jobs[p]={z,src+Bytes*link.a(),uint16_t(link.b()),code};
                __builtin_prefetch(reinterpret_cast<const uint8_t*>(z.vec)+Bytes*link.b(),0,2);
            };
            for(V j=0;j<3;++j)offer(used+j,h.small[j]);
            used+=min(3u,h.n);
            if(used>=Batch)consume();
            for(V j=3;j<h.n;++j){
                auto z=h.extra[j-3];if(lower+z.shift>upper)continue;
                offer(used++,z);if(used>=Batch)consume();
            }
        }
        if(used)consume();
        if(count<k&&gate<INF)return false;
        if(!ready)reduce();
        out.reserve(count);
        for(V i=0;i<count;++i)out.emplace_back(Key::length(best[i]),Key::id(best[i]));
        return true;
    }
    template<bool Track=false>Answer ask(V q,V k){
        if(!q||q>=address.size()||!k)throw invalid_argument("invalid query");
        if(!posts)return {};
        Answer out;
        bool ok=k<=12?eval<16,Track,8>(q,k,out):k<=32?eval<32,Track,16>(q,k,out):
            k<=64&&eval<64,Track,16>(q,k,out);
        if(ok)return out;
        if constexpr(Track)++log.wide;
        return inverse.finish<Track>(*this,q,k,frontier::Method::inverse,out);
    }
};
} // namespace lab::window
