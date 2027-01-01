#pragma once

#define NPROFILE
// algorithm config
#define NO_SHORTCUTS // turns off shortcut computation, resulting in smaller indexes but slower local queries

// use multi-threading for index construction
#define MULTI_THREAD 32 // determines threshold for multi-threading
#ifdef MULTI_THREAD
    #define MULTI_THREAD_DISTANCES 4 // number of parallel threads for label & shortcut computation
#endif

#include <cstdint>
#include <vector>
#include <cassert>
#include <unordered_map>
#include <mutex>
#include <queue>
#include <fstream>

namespace CT {

typedef uint32_t NodeID;
typedef uint32_t SubgraphID;
typedef uint32_t distance_t;
typedef std::pair<NodeID, NodeID> edge_t;
typedef std::pair<distance_t, uint16_t> edata_t;

const distance_t infinity = UINT32_MAX >> 1;

struct Neighbor;
class Graph;


struct CutIndex
{
    uint64_t partition_;
    uint16_t rank = 0;
    uint8_t cut_level;
    std::vector<uint16_t> dist_index;
    std::vector<distance_t> distances;
    CutIndex();
    bool empty() const;
};

namespace PBV
{
    uint64_t from(uint64_t bits, uint16_t length);
    uint64_t partition(uint64_t bv);
    uint16_t cut_level(uint64_t bv);
    uint16_t lca_level(uint64_t bv1, uint64_t bv2);
}

class FlatCutIndex
{
    char* data;
public:
    FlatCutIndex();
    FlatCutIndex(std::istream& is, size_t data_size) {
        data = (char*)calloc(data_size, 1);
        if (data == nullptr) {
            exit(1);
        }
        is.read(&data[0], data_size);

    }

    FlatCutIndex(const CutIndex &ci);
    bool operator==(FlatCutIndex other) const;
    uint64_t* partition_bitvector();
    const uint64_t* partition_bitvector() const;
    uint16_t* dist_index();
    const uint16_t* dist_index() const;
    distance_t* distances();
    const distance_t* distances() const;
    uint64_t partition() const;
    uint16_t cut_level() const;
    size_t size() const;
    size_t label_count() const;
    size_t cut_size(size_t cl) const;
    bool empty() const;
    friend class ContractionIndex;
};


struct ContractionLabel
{
    FlatCutIndex cut_index;
    uint16_t rank = 0;
    distance_t distance_offset;
    NodeID parent;
    ContractionLabel();
    size_t size() const;
};


class ContractionIndex
{
public:
    std::vector<ContractionLabel> labels;
    std::vector<std::unordered_map<uint64_t, std::vector<NodeID>>> local_cut_tree;
    static distance_t get_cut_level_distance(FlatCutIndex a, FlatCutIndex b, size_t cut_level);
    static size_t get_cut_level_hoplinks(FlatCutIndex a, FlatCutIndex b, size_t cut_level);
    distance_t get_local_distance(NodeID u, NodeID anc);
public:
    ContractionIndex(std::vector<CutIndex> &ci);
    ContractionIndex(std::istream& is);
    ~ContractionIndex();
    uint16_t dist_index(NodeID node) const;
    size_t size() const;
    size_t height() const;
    size_t label_count() const;
    void write(std::ostream& os) const;
};

template <typename T>
class TSQueue {
private:
    std::queue<T> m_queue;
    std::mutex m_mutex;
public:
    void push(T item);
    bool next(T& item);
    size_t size();
};

SubgraphID next_subgraph_id(bool reset = false);

struct Neighbor
{
    NodeID node;
    distance_t distance;
    Neighbor(NodeID node, distance_t distance);
    bool operator<(const Neighbor &other) const;
};


struct Node
{
    std::vector<Neighbor> neighbors;
    SubgraphID subgraph_id;
    Node(SubgraphID subgraph_id);
private:
    distance_t distance, outcopy_distance;
#ifdef MULTI_THREAD_DISTANCES
    distance_t distances[MULTI_THREAD_DISTANCES];
#endif
    NodeID inflow, outflow;
    uint16_t landmark_level;
    friend class Graph;
};


class MultiThreadNodeData : public std::vector<Node>
{
    thread_local static Node s_data, t_data;
public:
    Node& operator[](size_type pos);
    const Node& operator[](size_type pos) const;
    void normalize();
};

struct Partition
{
    std::vector<NodeID> left, right, cut;
    double rating() const;
};

struct PT{
    int dis;
    int x;
    PT(){
    }
    PT(int _dis, int _x){
        dis = _dis;
        x = _x;
    }
    bool operator < (const PT _pt) const{
        if (dis == _pt.dis)
            return x > _pt.x;
        return dis > _pt.dis;
    }
};


struct Edge
{
    NodeID a, b;
    distance_t d;
    Edge(NodeID a, NodeID b, distance_t d);
    bool operator<(Edge other) const;
};

struct DiffData
{
    NodeID node;
    distance_t dist_a, dist_b;
    int32_t diff() const;
    distance_t min() const;

    DiffData(NodeID node, distance_t dist_a, distance_t dist_b);
    static bool cmp_diff(DiffData x, DiffData y);

};


class Graph
{
public:
#ifdef MULTI_THREAD
    static MultiThreadNodeData node_data;
    static size_t thread_threshold;
#else
    static std::vector<Node> node_data;
#endif
    static NodeID s,t;
    std::vector<NodeID> nodes;
    SubgraphID subgraph_id;
    template<typename It>
    Graph(It begin, It end) : nodes(begin, end)
    {
        subgraph_id = next_subgraph_id(false);
        assign_nodes();
    }
    void assign_nodes();
    bool contains(NodeID node) const;
    void add_node(NodeID v);
    void remove_nodes(const std::vector<NodeID> &node_set);
    void run_dijkstra(NodeID v);
#ifdef MULTI_THREAD_DISTANCES
    void run_dijkstra_par(const std::vector<NodeID> &vertices);
    void run_dijkstra_llsub_par(const std::vector<NodeID> &vertices);
    void run_dijkstra_ll_par(const std::vector<NodeID> &vertices);
#endif
    void run_bfs(NodeID v);
    void run_flow_bfs_from_s();
    void run_flow_bfs_from_t();
    std::pair<NodeID,distance_t> get_furthest(NodeID v, bool weighted);
    Edge get_furthest_pair(bool weighted);
    void get_diff_data(std::vector<DiffData> &diff, NodeID a, NodeID b, bool weighted, bool pre_computed = false);
    void min_vertex_cuts(std::vector<std::vector<NodeID>> &cuts);
    void rough_partition_to_cuts(std::vector<std::vector<NodeID>> &cuts, const Partition &p);
    void complete_partition(Partition &p);
    static void extend_on_partition(std::vector<CutIndex> &ci, double balance, uint8_t cut_level, const std::vector<NodeID> &p, const std::vector<NodeID> &cut);
    void extend_cut_index(std::vector<CutIndex> &ci, double balance, uint8_t cut_level);
    bool is_undirected() const;
    std::vector<std::pair<distance_t,distance_t>> distances() const;
    std::vector<std::pair<NodeID,NodeID>> flow() const;
public:
    static size_t super_node_count();
    Graph(size_t node_count = 0);
    Graph(size_t node_count, const std::vector<Edge> &edges);
    void resize(size_t node_count);
    void add_edge(NodeID v, NodeID w, distance_t distance, bool add_reverse);
    void remove_isolated();
    void reset();
    size_t node_count() const;
    size_t degree(NodeID v) const;
    distance_t diameter(bool weighted);
    void get_connected_components(std::vector<std::vector<NodeID>> &cc);
    bool get_rough_partition(Partition &p, double balance, bool disconnected);
    void create_partition(Partition &p, double balance);
    size_t cut_tree(std::vector<CutIndex> &ci, double balance);
    std::vector<NodeID> localdistance_convexneighor_comp(std::vector<CutIndex> &ci, std::vector<std::vector<Neighbor>>& cp, std::vector<std::vector<NodeID>>& cn);
    NodeID random_node() const;
    friend MultiThreadNodeData;
};
void read_graph(Graph &g, std::istream &in);

}