// Build entirely from the original graph. There is no cut-order input
// to either timed implementation. Exact heap census links a separate TU.
#if defined(LC_CTLD)
#define LAB_ORIGINAL
#include "scratch.hpp"
#elif defined(LC_DEEP)
#include "ticket.hpp"
#else
#define LAB_LINEAGE
#define LAB_FRONTIER
#define LAB_RELAY
#define LAB_RESIDENCE
#define LAB_NORMAL_BATCH
#include "frontier.hpp"
#include "lineage.hpp"
#include "contact_resolve.hpp"
#endif
#include "lifecycle_work.hpp"
#if defined(LC_CTLD)
#include "CTLD.h"
#else
#include "CT.h"
#endif
#include <sys/stat.h>
namespace lab::lifecycle {
using namespace std;
inline void build_cut(const lab::Graph& graph,CT::Graph& gr,vector<CT::CutIndex>& ci,Logs& z,double start){
    for(V x=1;x<graph.size();++x)
        for(auto e:graph[x])gr.add_edge(x,e.v,e.w,false);
    CT::Graph::thread_threshold=numeric_limits<size_t>::max();
    srand(1);z.convert=now()-start;
    auto t=now();gr.cut_tree(ci,0.2);z.cut=now()-t;
    if(ci.size()!=graph.size())throw logic_error("cut dimension mismatch");
}
inline void drop_graph(){
    CT::Graph::node_data.clear();CT::Graph::node_data.shrink_to_fit();
}
#ifdef LC_CTLD
constexpr const char* arm="ctld";
struct Quiet{
    streambuf* prev=cout.rdbuf(cerr.rdbuf());
    ~Quiet(){cout.rdbuf(prev);}
};
struct File:Scratch{
    explicit File(const Work& w){
        if(!fp)throw runtime_error("scratch unavailable");
        fprintf(fp,"%zu\n",w.objs.size());
        for(V x:w.objs)fprintf(fp,"%u\n",x);
        rewind(fp);
    }
};
struct Store{
    unique_ptr<CT::ContractionIndex> tree;
    vector<List> cn;
    List bu;
    V height=0;
    U original=0,measured=0;
    U mutable_size()const{
        if(!measuring())return 0;
        U b=0;
        using Pair=typename decay_t<decltype(tree->local_cut_tree)>::value_type::value_type;
        using Node=std::__detail::_Hash_node<Pair,false>;
        for(const auto& map:tree->local_cut_tree){
            if(map.bucket_count()>1)b+=map.bucket_count()*sizeof(void*);
            b+=map.size()*sizeof(Node);
        }
        return b;
    }
    U static_size()const{
        if(!measuring())return 0;
        auto& local=tree->local_cut_tree;
        U b=sizeof(*tree)+tree->labels.capacity()*sizeof(CT::ContractionLabel)
            +local.capacity()*sizeof(local[0])+mutable_size();
        for(auto& row:local)for(auto& [id,v]:row)b+=v.capacity()*sizeof(V);
        return b;
    }
    void construct(const lab::Graph& graph,const string&,Logs& z){
        V n=graph.size()-1;z.core=n;
        double start=now();
        {
            CT::Graph gr(n);vector<CT::CutIndex> ci;
            build_cut(graph,gr,ci,z,start);
            auto t=now();gr.reset();
            for(V x=1;x<=n;++x)ci[x].distances.reserve(ci[x].dist_index.back());
            vector<vector<CT::Neighbor>> cp;
            bu=gr.localdistance_convexneighor_comp(ci,cp,cn);
            cp.clear();cp.shrink_to_fit();drop_graph();
            if(measuring()){
                for(V v=1;v<=n;++v){
                    auto& p=ci[v];
                    z.flat+=8+((p.dist_index.size()*2+3)&~size_t(3))+4*p.distances.size();
                }
            }
            tree=make_unique<CT::ContractionIndex>(ci);height=tree->height();
            if(measuring()){
                original=mutable_size();measured=static_size();
                U direct=0;
                for(V v=1;v<=n;++v)direct+=tree->labels[v].cut_index.size();
                if(z.flat!=direct)throw logic_error("flat buffer dimensions "+to_string(z.flat)+" vs "+to_string(direct));
            }
            z.labels=now()-t;
        }
        z.prepare=now()-start;
    }
    void teardown(Logs& z){
        z.extra=release([&]{List().swap(bu);vector<List>().swap(cn);});
        auto end=mutable_size()-original;
        if(static_size()!=measured+end)throw logic_error("unexpected nonempty extension of cut tree");
        auto observed=release([&]{tree.reset();});
        if(measured+end!=observed)throw logic_error("cut bytes differ from teardown "+to_string(measured+end)+" "+to_string(observed));
        z.shared=measured+z.flat;z.growth=end;
    }
};
struct Client{
    Store& s;V k;
    unique_ptr<CTLD::LKNN> x;
    void drop(){x.reset();}
    void edit(char op,V v){
        if(op=='i')x->insert_candidate(v,*s.tree);
        else x->delete_candidate(v,*s.tree,s.height);
    }
    List query(V v){return x->query_heap(v,k,*s.tree);}
    bool member(V v){return x->candidates[v];}
    U grew()const{return s.mutable_size()-s.original;}
    U calculate()const{
        if(!measuring())return 0;
        U total=sizeof(*x)+x->candidates.capacity()/8;
        auto add=[&](const auto& vec){total+=vec.capacity()*sizeof(vec[0]);};
        auto nested=[&](const auto& vec){add(vec);for(auto& v:vec)add(v);};
        add(x->node_num);add(x->lknn_list);add(x->lknn_list_tail);add(x->visited_);add(x->tmp_dist);
        nested(x->ancs);nested(x->cp);nested(x->cn);add(x->node_link_recorder);add(x->node_link_recorder_head);
        total+=accumulate(x->node_num.begin(),x->node_num.end(),U(0))*sizeof(CTLD::linked_node);
        return total;
    }
    U signature(V n){
        U h=n;
        for(V v=1;v<=n;++v){
            h=hash_id(hash_id(h,v),x->candidates[v]);
            h=hash_id(h,x->cn[v].size());for(V y:x->cn[v])h=hash_id(h,y);
            h=hash_id(h,x->node_num[v]);int sz=0;
            CTLD::linked_node* last=nullptr;
            for(auto p=x->lknn_list[v];p;p=p->next_nn){
                if(p->prev_nn!=last||p->parent!=v)throw logic_error("list links");
                h=hash_id(hash_id(h,p->node_id),p->dist);++sz;last=p;
            }
            if(sz!=x->node_num[v]||last!=x->lknn_list_tail[v])throw logic_error("list extent");
            last=nullptr;
            for(auto p=x->node_link_recorder_head[v];p;p=p->next_list_pos){
                if(p->prev_list_pos!=last||p->node_id!=v)throw logic_error("reverse links");
                h=hash_id(hash_id(h,p->parent),p->dist);last=p;
            }
            if(last!=x->node_link_recorder[v])throw logic_error("reverse tail");
        }
        return h;
    }
};
struct Starter{
    Store& s;unique_ptr<File> f;
    void write(const Work& w,Record& r){
        Quiet quiet;auto t=now();
        f=make_unique<File>(w);
        {
            CTLD::LKNN a(r.n+2,s.height,f->fp);a.MAX_K=r.k;a.cn=s.cn;
            double t1=now();
            a.lknn_inference(*s.tree,s.bu);double t2=now();r.infer=t2-t1;
            a.write_knn(f->path,r.n);r.write=now()-t2;
        }
        rewind(f->fp);r.init=now()-t;
        struct stat st{};
        if(stat(f->path.c_str(),&st)||st.st_size<=0)throw runtime_error("scratch size");
        r.ct_blob=st.st_size;
    }
    void open(Client& client,Record& r,bool first){
        Quiet quiet;
        auto t=now();rewind(f->fp);
        client.x=make_unique<CTLD::LKNN>(r.n+3,s.height,f->fp);
        client.x->MAX_K=r.k;client.x->read_knn(f->path,*s.tree);
        if(first){r.read=now()-t;r.init+=r.read;}
    }
    // Supplemental comparison. The original inference and insertion helper
    // are used to materialize precisely the same membership and reverse links
    // without the large intermediate text file. The timed base is unchanged.
    void direct(const Work& w,Record& r,const Instance& z,Oracle& oracle){
        Quiet quiet;Client a{s,r.k,{}};
        auto t=now();
        {
            File tmp(w);
            CTLD::LKNN p(r.n+2,s.height,tmp.fp);p.MAX_K=r.k;p.cn=s.cn;
            p.lknn_inference(*s.tree,s.bu);
            rewind(tmp.fp);
            a.x=make_unique<CTLD::LKNN>(r.n+3,s.height,tmp.fp);
            a.x->MAX_K=r.k;
            for(V j=1;j<=r.n;++j){
                for(auto q=p.lknn_list[j];q;q=q->next_nn)a.x->insert_nn(q->node_id,j,*s.tree);
                a.x->node_num[j]=p.node_num[j];a.x->cn[j].swap(p.cn[j]);
            }
        }
        r.inside=now()-t;r.altrefs=a.signature(r.n);
        check(r.refs&&r.refs==r.altrefs,"in-memory and restored lists differ");
        auto live=w.active;
        for(V j=0;j<256;++j){
            auto [op,v]=w.updates[j];a.edit(op,v);edit_state(live,op,v);
            if((j&31)==31){V q=z.reg.after[j];oracle.verify(q,live,a.query(q),r,true);++r.alternate;}
        }
        a.drop();
    }
};
#else
#ifdef LC_DEEP
constexpr const char* arm="deep";
using Table=big_window::Table;using Geometry=big_window::Geometry;
using Index=ticket::Reader<16,false,12>;
// One static index per initial density profile. See ticket.py.
#ifdef TICKET_SPARSE
constexpr V width=4096,horizon=256;
#else
constexpr V width=512,horizon=384;
#endif
#else
constexpr const char* arm="prune";
using Table=window::Table;using Geometry=window::Geometry;
using Index=window::Reader<3>;
constexpr V width=1024,horizon=192;
#endif
struct Store{
    unique_ptr<Core> c;
    unique_ptr<Table> tbl;
    void construct(const lab::Graph& graph,const string& code,Logs& z){
        auto start=now();
        c=make_unique<Core>(graph,true);z.core=c->g.size()-1;
        vector<V>().swap(c->step);vector<V>().swap(c->peeled);
        z.peel=now()-start;
        List seq;
        {
            vector<CutMeta> meta;
            if(false)meta=Hierarchy::metadata(code,true,"ct",z.core);
            else{
                auto t=now();CT::Graph gr(z.core);vector<CT::CutIndex> ci;
                build_cut(c->g,gr,ci,z,t);
                meta.resize(ci.size());
                for(V v=1;v<ci.size();++v){
                    auto& p=ci[v];
                    if(p.dist_index.empty()||!p.dist_index.back())throw logic_error("cut depth missing");
                    meta[v]={p.partition_,V(p.dist_index.back()-1),p.cut_level};
                }
                drop_graph();
            }
            z.order=ordered_hash(meta);
            seq=Hierarchy::choose_order(c->g,meta,"ct");
        }
        auto t=now();
        auto h=make_unique<Hierarchy>(c->g,move(seq));
        auto geom=make_shared<Geometry>(*h,*c,width);
        z.labels=now()-t;t=now();
        auto& m=*geom->store->maps[0];
        {
            contact_resolve::Dictionary base(*h,*c,m,width,horizon);
            contact_resolve::SelectionPlan plan(base,contact_resolve::trimmed);
            flow_columns::Columns flow(*c,m,horizon,base.prices,plan.groups,0);
            tbl=make_unique<Table>(geom,flow,3,4);
        }
        h.reset();geom->finish(graph);tbl->attach();lab::Graph().swap(c->g);List().swap(c->orig);
        z.project=now()-t;z.prepare=now()-start;
    }
    void teardown(Logs& z){z.shared=release([&]{tbl.reset();c.reset();});}
};
struct Client{
    Store& s;V k;
    unique_ptr<Index> x;
    void drop(){x.reset();}
    void edit(char op,V v){x->change(op,v);}
    List query(V v){
        auto a=x->ask(v,k);List ids;ids.reserve(a.size());
        for(auto [d,u]:a)ids.push_back(u);
        return ids;
    }
    bool member(V v){return bool(x->address[v].pos[0]);}
    U grew()const{return 0;}
    U calculate()const{return 0;}
};
#endif


} // namespace lab::lifecycle
