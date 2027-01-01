#include "CT.h"
#include "util.h"

#include <vector>
#include <queue>
#include <cassert>
#include <algorithm>
#include <iostream>
#include <cmath>
#include <unordered_set>
#include <thread>
#include <atomic>
#include <cstring>
#include <random>

#include "CTLD.h"

using namespace std;


#define MULTI_CUT
static const bool weighted_furthest = false;
static const bool weighted_diff = false;

namespace CT {
static const NodeID NO_NODE = 0;
static const SubgraphID NO_SUBGRAPH = 0;
static const uint16_t MAX_CUT_LEVEL = 58;

#ifndef NPROFILE
    static atomic<double> t_partition, t_label, t_shortcut;
    #define START_TIMER util::start_timer()
    #define STOP_TIMER(var) var += util::stop_timer()
#else
    #define START_TIMER
    #define STOP_TIMER(var)
#endif

uint16_t get_offset(const uint16_t *dist_index, size_t cut_level)
{
    return cut_level ? dist_index[cut_level - 1] : 0;
}

CutIndex::CutIndex() : partition_(0), cut_level(0) {}


bool CutIndex::empty() const
{
    return dist_index.empty();
}

static distance_t get_cut_level_distance(const CutIndex &a, const CutIndex &b, size_t cut_level)
{
    distance_t min_dist = infinity;
    uint16_t a_offset = get_offset(&a.dist_index[0], cut_level);
    uint16_t b_offset = get_offset(&b.dist_index[0], cut_level);
    const distance_t* a_ptr = &a.distances[0] + a_offset;
    const distance_t* b_ptr = &b.distances[0] + b_offset;
    const distance_t* a_end = a_ptr + min(a.dist_index[cut_level] - a_offset, b.dist_index[cut_level] - b_offset);
    while (a_ptr != a_end)
    {
        distance_t dist = *a_ptr + *b_ptr;
        if (dist < min_dist)
            min_dist = dist;
        a_ptr++;
        b_ptr++;
    }
    return min_dist;
}

namespace PBV
{

uint64_t from(uint64_t bits, uint16_t length)
{
    if (length == 0)
        return 0;
    return (bits << (64 - length) >> (58 - length)) | length;
}

uint64_t partition(uint64_t bv)
{
    return bv >> 6;
}

uint16_t cut_level(uint64_t bv)
{
    return bv & 63ul;
}

uint16_t lca_level(uint64_t bv1, uint64_t bv2)
{
    uint16_t lca_level = min(cut_level(bv1), cut_level(bv2));
    uint64_t p1 = partition(bv1), p2 = partition(bv2);
    if (p1 != p2)
    {
        uint16_t diff_level = __builtin_ctzll(p1 ^ p2);
        if (diff_level < lca_level)
            lca_level = diff_level;
    }
    return lca_level;
}
}


template<typename T>
size_t aligned(size_t size);

template<>
size_t aligned<uint32_t>(size_t size)
{
    size_t mod = size & 3ul;
    return mod ? size + (4 - mod) : size;
}

FlatCutIndex::FlatCutIndex() : data(nullptr)
{
}

FlatCutIndex::FlatCutIndex(const CutIndex &ci)
{
    size_t data_size = sizeof(uint64_t) + aligned<distance_t>(ci.dist_index.size() * sizeof(uint16_t)) + ci.distances.size() * sizeof(distance_t);
    data = (char*)calloc(data_size, 1);
    *partition_bitvector() = PBV::from(ci.partition_, ci.cut_level);
    memcpy(dist_index(), &ci.dist_index[0], ci.dist_index.size() * sizeof(uint16_t));
    memcpy(distances(), &ci.distances[0], ci.distances.size() * sizeof(distance_t));
}

bool FlatCutIndex::operator==(FlatCutIndex other) const
{
    return data == other.data;
}

uint64_t* FlatCutIndex::partition_bitvector()
{
    return (uint64_t*)data;
}

const uint64_t* FlatCutIndex::partition_bitvector() const
{
    return (uint64_t*)data;
}

uint16_t* FlatCutIndex::dist_index()
{
    return (uint16_t*)(data + sizeof(uint64_t));
}

const uint16_t* FlatCutIndex::dist_index() const
{
    return (uint16_t*)(data + sizeof(uint64_t));
}


distance_t* FlatCutIndex::distances()
{
    return (distance_t*)(data + sizeof(uint64_t) + aligned<distance_t>((cut_level() + 1) * sizeof(uint16_t)));
}

const distance_t* FlatCutIndex::distances() const
{
    return (distance_t*)(data + sizeof(uint64_t) + aligned<distance_t>((cut_level() + 1) * sizeof(uint16_t)));
}

uint64_t FlatCutIndex::partition() const
{
    return PBV::partition(*partition_bitvector());
}

uint16_t FlatCutIndex::cut_level() const
{
    return PBV::cut_level(*partition_bitvector());
}

size_t FlatCutIndex::size() const
{
    size_t total = sizeof(uint64_t);
    total += aligned<distance_t>((cut_level() + 1) * sizeof(uint16_t));
    total += dist_index()[cut_level()] * sizeof(distance_t);
    return total;
}

size_t FlatCutIndex::label_count() const
{
    return dist_index()[cut_level()];
}

size_t FlatCutIndex::cut_size(size_t cl) const
{
    return cl == 0 ? *dist_index() : dist_index()[cl] - dist_index()[cl - 1];
}


bool FlatCutIndex::empty() const
{
    return data == nullptr;
}


ContractionLabel::ContractionLabel() : distance_offset(0), parent(NO_NODE)
{
}

size_t ContractionLabel::size() const
{
    size_t total = sizeof(FlatCutIndex) + sizeof(distance_t) + 1;
    if (distance_offset == 0)
        total += cut_index.size();
    return total;
}


template<typename T>
static void clear_and_shrink(vector<T> &v)
{
    v.clear();
    v.shrink_to_fit();
}

ContractionIndex::ContractionIndex(vector<CutIndex> &ci)
{
    labels.resize(ci.size());
    for (NodeID node = 1; node < ci.size(); node++)
    {
        labels[node].cut_index = FlatCutIndex(ci[node]);
        labels[node].rank = ci[node].rank;

        uint8_t cut_level = ci[node].cut_level;
        uint64_t partition_level = ci[node].partition_;
        if (cut_level >= local_cut_tree.size()) {
            local_cut_tree.resize(cut_level + 1);
        }
        if (labels[node].rank >= local_cut_tree[cut_level][partition_level].size()) {
            local_cut_tree[cut_level][partition_level].resize(labels[node].rank+1);
        }
        local_cut_tree[cut_level][partition_level][labels[node].rank] = node;
        clear_and_shrink(ci[node].dist_index);
        clear_and_shrink(ci[node].distances);
    }
    clear_and_shrink(ci);
}


ContractionIndex::~ContractionIndex()
{
    for (NodeID node = 1; node < labels.size(); node++)
        if (!labels[node].cut_index.empty() && labels[node].distance_offset == 0)
            free(labels[node].cut_index.data);
}

distance_t ContractionIndex::get_cut_level_distance(FlatCutIndex a, FlatCutIndex b, size_t cut_level)
{
    distance_t min_dist = infinity;
    uint16_t a_offset = get_offset(a.dist_index(), cut_level);
    uint16_t b_offset = get_offset(b.dist_index(), cut_level);
    const distance_t* a_ptr = a.distances() + a_offset;
    const distance_t* b_ptr = b.distances() + b_offset;
    const distance_t* a_end = a_ptr + min(a.dist_index()[cut_level] - a_offset, b.dist_index()[cut_level] - b_offset);
    while (a_ptr != a_end)
    {
        distance_t dist = *a_ptr + *b_ptr;
        if (dist < min_dist)
            min_dist = dist;
        a_ptr++;
        b_ptr++;
    }
    return min_dist;
}

distance_t ContractionIndex::get_local_distance(NodeID u, NodeID anc) {
    FlatCutIndex u_index = labels[u].cut_index;
    size_t cut_level = labels[anc].cut_index.cut_level();
    uint16_t a_offset = get_offset(u_index.dist_index(), cut_level);
    const distance_t* a_ptr = u_index.distances() + a_offset;
    return a_ptr[labels[anc].rank];
}

size_t ContractionIndex::get_cut_level_hoplinks(FlatCutIndex a, FlatCutIndex b, size_t cut_level)
{
    return min(a.cut_size(cut_level), b.cut_size(cut_level));
}

uint16_t ContractionIndex::dist_index(NodeID node) const
{
    FlatCutIndex const& ci = labels[node].cut_index;
    uint16_t index = get_offset(ci.dist_index(), ci.cut_level());
    while (ci.distances()[index] != 0)
        index++;
    return index;
}

size_t ContractionIndex::size() const
{
    size_t total = 0;
    for (NodeID node = 1; node < labels.size(); node++)
    {
        if (!labels[node].cut_index.empty())
            total += labels[node].size();
    }
    return total;
}

size_t ContractionIndex::height() const
{
    uint16_t max_cut_level = 0;
    for (NodeID node = 1; node < labels.size(); node++)
        if (!labels[node].cut_index.empty())
            max_cut_level = max(max_cut_level, labels[node].cut_index.cut_level());
    return max_cut_level;
}


size_t ContractionIndex::label_count() const
{
    size_t total = 0;
    for (NodeID node = 1; node < labels.size(); node++)
        if (!labels[node].cut_index.empty() && labels[node].distance_offset == 0)
            total += labels[node].cut_index.label_count();
    return total;
}




void ContractionIndex::write(ostream& os) const
{
    size_t node_count = labels.size() - 1;
    os.write((char*)&node_count, sizeof(size_t));
    size_t height = this->height();
    os.write((char*)&height, sizeof(size_t));
    for (NodeID node = 1; node < labels.size(); node++)
    {
        ContractionLabel cl = labels[node];
        os.write((char*)&cl.distance_offset, sizeof(distance_t));
        if (cl.distance_offset == 0)
        {
            size_t data_size = cl.cut_index.size();
            os.write((char*)&data_size, sizeof(size_t));
            os.write(cl.cut_index.data, data_size);
            os.write(reinterpret_cast<const char*>(&cl.rank), sizeof(cl.rank));
        }
        else
            os.write((char*)&cl.parent, sizeof(NodeID));
    }
}


ContractionIndex::ContractionIndex(istream& is)
{
    size_t node_count = 0;
    is.read((char*)&node_count, sizeof(size_t));
    size_t height_ = 0;
    is.read((char*)&height_, sizeof(size_t));
    std::cout << "Tree height: " << height_ << std::endl;
    labels.clear();
    labels.resize(node_count + 1);
    local_cut_tree.clear();
    for (NodeID node = 1; node < labels.size(); node++) {
        ContractionLabel &cl = labels[node];
        is.read((char*)&cl.distance_offset, sizeof(distance_t));

        if (cl.distance_offset != 0) {
            std::cout << "offset is not correct" << std::endl;
        }

        size_t data_size = 0;
        is.read(reinterpret_cast<char*>(&data_size), sizeof(size_t));
        cl.cut_index = FlatCutIndex(is, data_size);

        is.read(reinterpret_cast<char*>(&cl.rank), sizeof(cl.rank));

        uint8_t cut_level = cl.cut_index.cut_level();
        uint64_t partition_level =  cl.cut_index.partition();

        if (local_cut_tree.size() <= cut_level) local_cut_tree.resize(cut_level+1);
        if (local_cut_tree[cut_level][partition_level].size() <= cl.rank) {
            local_cut_tree[cut_level][partition_level].resize(cl.rank+1);
        }
        local_cut_tree[cut_level][partition_level][cl.rank] =node;

       
    }
}


SubgraphID next_subgraph_id(bool reset)
{
    static atomic<SubgraphID> next_id = 1;
    if (reset)
        next_id = 1;
    return next_id++;
}


Neighbor::Neighbor(NodeID node, distance_t distance) : node(node), distance(distance)
{
}

bool Neighbor::operator<(const Neighbor &other) const
{
    return node < other.node;
}

Node::Node(SubgraphID subgraph_id) : subgraph_id(subgraph_id)
{
    distance = outcopy_distance = 0;
    inflow = outflow = NO_NODE;
    landmark_level = 0;
}

Node& MultiThreadNodeData::operator[](size_type pos)
{
    if (pos == Graph::s)
        return s_data;
    if (pos == Graph::t)
        return t_data;
    return vector::operator[](pos);
}

const Node& MultiThreadNodeData::operator[](size_type pos) const
{
    if (pos == Graph::s)
        return s_data;
    if (pos == Graph::t)
        return t_data;
    return vector::operator[](pos);
}

void MultiThreadNodeData::normalize()
{
    vector::operator[](Graph::s) = s_data;
    vector::operator[](Graph::t) = t_data;
}

double Partition::rating() const
{
    size_t l = left.size(), r = right.size(), c = cut.size();
    return min(l, r) / (c * c + 1.0);
}

Edge::Edge(NodeID a, NodeID b, distance_t d) : a(a), b(b), d(d)
{
}

bool Edge::operator<(Edge other) const
{
    return a < other.a
        || (a == other.a && b < other.b)
        || (a == other.a && b == other.b && d < other.d);
}

int32_t DiffData::diff() const
{
    return static_cast<int32_t>(dist_a) - static_cast<int32_t>(dist_b);
}

distance_t DiffData::min() const
{
    return std::min(dist_a, dist_b);
}

DiffData::DiffData(NodeID node, distance_t dist_a, distance_t dist_b) : node(node), dist_a(dist_a), dist_b(dist_b)
{
}

bool DiffData::cmp_diff(DiffData x, DiffData y)
{
    return x.diff() < y.diff();
}

thread_local Node MultiThreadNodeData::s_data(NO_SUBGRAPH), MultiThreadNodeData::t_data(NO_SUBGRAPH);
#ifdef MULTI_THREAD
MultiThreadNodeData Graph::node_data;
size_t Graph::thread_threshold;
#else
vector<Node> Graph::node_data;
#endif
NodeID Graph::s, Graph::t;


bool Graph::contains(NodeID node) const
{
    return node_data[node].subgraph_id == subgraph_id;
}

Graph::Graph(size_t node_count)
{
    subgraph_id = next_subgraph_id(true);
    node_data.clear();
    resize(node_count);
}

Graph::Graph(size_t node_count, const vector<Edge> &edges) : Graph(node_count)
{
    for (Edge e : edges)
        add_edge(e.a, e.b, e.d, true);
}

void Graph::resize(size_t node_count)
{
    node_data.clear();
    node_data.resize(node_count + 3, Node(subgraph_id));
    s = node_count + 1;
    t = node_count + 2;
    node_data[0].subgraph_id = node_data[s].subgraph_id = node_data[t].subgraph_id = NO_SUBGRAPH;
    nodes.reserve(node_count);
    for (NodeID node = 1; node <= node_count; node++)
        nodes.push_back(node);
#ifdef MULTI_THREAD
    thread_threshold = max(node_count / MULTI_THREAD, static_cast<size_t>(1000));
#endif
}

void Graph::add_edge(NodeID v, NodeID w, distance_t distance, bool add_reverse)
{
    bool exists = false;
    for (Neighbor &n : node_data[v].neighbors)
        if (n.node == w)
        {
            exists = true;
            n.distance = min(n.distance, distance);
            break;
        }
    if (!exists)
        node_data[v].neighbors.push_back(Neighbor(w, distance));
    if (add_reverse)
        add_edge(w, v, distance, false);
}



void Graph::remove_isolated()
{
    unordered_set<NodeID> isolated;
    for (NodeID node : nodes)
        if (degree(node) == 0)
        {
            isolated.insert(node);
            node_data[node].subgraph_id = NO_SUBGRAPH;
        }
    std::erase_if(nodes, [&isolated](NodeID node) { return isolated.contains(node); });
}

void Graph::reset()
{
    nodes.clear();
    for (NodeID node = 1; node < node_data.size() - 2; node++)
    {
        if (!node_data[node].neighbors.empty())
        {
            nodes.push_back(node);
            node_data[node].subgraph_id = subgraph_id;
        }
    }
    node_data[s].subgraph_id = NO_SUBGRAPH;
    node_data[t].subgraph_id = NO_SUBGRAPH;
}

void Graph::add_node(NodeID v)
{
    nodes.push_back(v);
    node_data[v].subgraph_id = subgraph_id;
}

void Graph::remove_nodes(const vector<NodeID> &node_set)
{
    util::remove_set(nodes, node_set);
    for (NodeID node : node_set)
        node_data[node].subgraph_id = NO_NODE;
}

size_t Graph::node_count() const
{
    return nodes.size();
}



size_t Graph::degree(NodeID v) const
{
    size_t deg = 0;
    for (Neighbor n : node_data[v].neighbors)
        if (contains(n.node))
            deg++;
    return deg;
}







void Graph::assign_nodes()
{
    for (NodeID node : nodes)
        node_data[node].subgraph_id = subgraph_id;
}

template <typename T>
void TSQueue<T>::push(T item)
{
        std::lock_guard<std::mutex> lock(m_mutex);
        m_queue.push(item);
}

template <typename T>
bool TSQueue<T>::next(T& item)
{
        std::lock_guard<std::mutex> lock(m_mutex);
        if (m_queue.empty()) {
                return false;
        }

        item = m_queue.front();
        m_queue.pop();
        return true;
}

struct SearchNode
{
    distance_t distance;
    NodeID node;
    bool operator<(const SearchNode &other) const { return distance > other.distance; }
    SearchNode(distance_t distance, NodeID node) : distance(distance), node(node) {}
};

void Graph::run_dijkstra(NodeID v)
{
    for (NodeID node : nodes) {
        node_data[node].distance = infinity;
    }
    node_data[v].distance = 0;
    priority_queue<SearchNode> q;
    q.push(SearchNode(0, v));
    while (!q.empty())
    {
        SearchNode next = q.top();
        q.pop();

        for (Neighbor n : node_data[next.node].neighbors)
        {
            if (!contains(n.node))
                continue;
            distance_t new_dist = next.distance + n.distance;
            if (new_dist < node_data[n.node].distance)
            {
                node_data[n.node].distance = new_dist;
                q.push(SearchNode(new_dist, n.node));
            } else if(new_dist == node_data[n.node].distance) {
	    }
        }
    }
}


#ifdef MULTI_THREAD_DISTANCES
void Graph::run_dijkstra_par(const vector<NodeID> &vertices)
{
    vector<thread> threads;
    auto dijkstra = [this](NodeID v, size_t distance_id) {
        for (NodeID node : nodes)
            node_data[node].distances[distance_id] = infinity;
        node_data[v].distances[distance_id] = 0;
        priority_queue<SearchNode> q;
        q.push(SearchNode(0, v));
        while (!q.empty())
        {
            SearchNode next = q.top();
            q.pop();

            for (Neighbor n : node_data[next.node].neighbors)
            {
                if (!contains(n.node))
                    continue;
                distance_t new_dist = next.distance + n.distance;
                if (new_dist < node_data[n.node].distances[distance_id])
                {
                    node_data[n.node].distances[distance_id] = new_dist;
                    q.push(SearchNode(new_dist, n.node));
                }
            }
        }
    };
    for (size_t i = 0; i < vertices.size(); i++)
        threads.push_back(thread(dijkstra, vertices[i], i));
    for (size_t i = 0; i < vertices.size(); i++)
        threads[i].join();
}

void Graph::run_dijkstra_llsub_par(const std::vector<NodeID> &vertices)
{
    vector<thread> threads;
    auto dijkstra = [this](NodeID v, size_t distance_id) {
        const uint16_t pruning_level = node_data[v].landmark_level;
        for (NodeID node : nodes)
            node_data[node].distances[distance_id] = infinity;
        node_data[v].distances[distance_id] = 0;
        priority_queue<SearchNode> q;
        q.push(SearchNode(0, v));
        while (!q.empty())
        {
            SearchNode next = q.top();
            q.pop();

            for (Neighbor n : node_data[next.node].neighbors)
            {
                Node &n_data = node_data[n.node];
                if (!contains(n.node) || n_data.landmark_level >= pruning_level)
                    continue;
                distance_t new_dist = next.distance + n.distance;
                if (new_dist < n_data.distances[distance_id])
                {
                    n_data.distances[distance_id] = new_dist;
                    q.push(SearchNode(new_dist, n.node));
                }
            }
        }
    };
    for (size_t i = 0; i < vertices.size(); i++)
        threads.push_back(thread(dijkstra, vertices[i], i));
    for (size_t i = 0; i < vertices.size(); i++)
        threads[i].join();
}
#endif

void Graph::run_bfs(NodeID v)
{
    for (NodeID node : nodes)
        node_data[node].distance = infinity;
    node_data[v].distance = 0;
    queue<NodeID> q;
    q.push(v);
    while (!q.empty())
    {
        NodeID next = q.front();
        q.pop();

        distance_t new_dist = node_data[next].distance + 1;
        for (Neighbor n : node_data[next].neighbors)
        {
            if (contains(n.node) && node_data[n.node].distance == infinity)
            {
                node_data[n.node].distance = new_dist;
                q.push(n.node);
            }
        }
    }
}

struct FlowNode
{
    NodeID node;
    bool outcopy;
    FlowNode(NodeID node, bool outcopy) : node(node), outcopy(outcopy) {}
};
ostream& operator<<(ostream &os, FlowNode fn)
{
    return os << "(" << fn.node << "," << (fn.outcopy ? "T" : "F") << ")";
}

bool update_distance(distance_t &d, distance_t d_new)
{
    if (d > d_new)
    {
        d = d_new;
        return true;
    }
    return false;
}

void Graph::run_flow_bfs_from_s()
{
    for (NodeID node : nodes)
        node_data[node].distance = node_data[node].outcopy_distance = infinity;
    node_data[t].distance = node_data[t].outcopy_distance = 0;
    queue<FlowNode> q;
    for (Neighbor n : node_data[s].neighbors)
        if (contains(n.node) && node_data[n.node].inflow != s)
        {
            node_data[n.node].distance = 1;
            node_data[n.node].outcopy_distance = 1;
            q.push(FlowNode(n.node, false));
        }
    while (!q.empty())
    {
        FlowNode fn = q.front();
        q.pop();

        distance_t fn_dist = fn.outcopy ? node_data[fn.node].outcopy_distance : node_data[fn.node].distance;
        NodeID inflow = node_data[fn.node].inflow;
        if (inflow != NO_NODE && !fn.outcopy)
        {
            if (update_distance(node_data[inflow].outcopy_distance, fn_dist + 1))
            {
                update_distance(node_data[inflow].distance, fn_dist + 1);
                q.push(FlowNode(inflow, true));
            }
        }
        else
        {
            for (Neighbor n : node_data[fn.node].neighbors)
            {
                if (!contains(n.node))
                    continue;
                if (n.node == inflow)
                {
                    if (update_distance(node_data[n.node].outcopy_distance, fn_dist + 1))
                    {
                        update_distance(node_data[n.node].distance, fn_dist + 1);
                        q.push(FlowNode(n.node, true));
                    }
                }
                else
                {
                    if (update_distance(node_data[n.node].distance, fn_dist + 1))
                    {
                        if (node_data[n.node].inflow == NO_NODE)
                            update_distance(node_data[n.node].outcopy_distance, fn_dist + 1);
                        q.push(FlowNode(n.node, false));
                    }
                }
            }
        }
    }
}

void Graph::run_flow_bfs_from_t()
{
    for (NodeID node : nodes)
        node_data[node].distance = node_data[node].outcopy_distance = infinity;
    node_data[t].distance = node_data[t].outcopy_distance = 0;
    queue<FlowNode> q;
    for (Neighbor n : node_data[t].neighbors)
        if (contains(n.node) && node_data[n.node].outflow != t)
        {
            node_data[n.node].outcopy_distance = 1;
            node_data[n.node].distance = 1;
            q.push(FlowNode(n.node, true));
        }
    while (!q.empty())
    {
        FlowNode fn = q.front();
        q.pop();

        distance_t fn_dist = fn.outcopy ? node_data[fn.node].outcopy_distance : node_data[fn.node].distance;
        NodeID outflow = node_data[fn.node].outflow;
        if (outflow != NO_NODE && fn.outcopy)
        {
            if (update_distance(node_data[outflow].distance, fn_dist + 1))
            {
                update_distance(node_data[outflow].outcopy_distance, fn_dist + 1);
                q.push(FlowNode(outflow, false));
            }
        }
        else
        {
            for (Neighbor n : node_data[fn.node].neighbors)
            {
                if (!contains(n.node))
                    continue;
                if (n.node == outflow)
                {
                    if (update_distance(node_data[n.node].distance, fn_dist + 1))
                    {
                        update_distance(node_data[n.node].outcopy_distance, fn_dist + 1);
                        q.push(FlowNode(n.node, false));
                    }
                }
                else
                {
                    if (update_distance(node_data[n.node].outcopy_distance, fn_dist + 1))
                    {
                        if (node_data[n.node].outflow == NO_NODE)
                            update_distance(node_data[n.node].distance, fn_dist + 1);
                        q.push(FlowNode(n.node, true));
                    }
                }
            }
        }
    }
}




pair<NodeID,distance_t> Graph::get_furthest(NodeID v, bool weighted)
{
    NodeID furthest = v;

    weighted ? run_dijkstra(v) : run_bfs(v);
    for (NodeID node : nodes)
        if (node_data[node].distance > node_data[furthest].distance)
            furthest = node;
    return make_pair(furthest, node_data[furthest].distance);
}

Edge Graph::get_furthest_pair(bool weighted)
{
    distance_t max_dist = 0;
    NodeID start = nodes[0];
    pair<NodeID,distance_t> furthest = get_furthest(start, weighted);
    while (furthest.second > max_dist)
    {
        max_dist = furthest.second;
        start = furthest.first;
        furthest = get_furthest(start, weighted);
    }
    return Edge(start, furthest.first, max_dist);
}

distance_t Graph::diameter(bool weighted)
{
    if (nodes.size() < 2)
        return 0;
    return get_furthest_pair(weighted).d;
}


void Graph::get_diff_data(std::vector<DiffData> &diff, NodeID a, NodeID b, bool weighted, bool pre_computed)
{
    diff.reserve(nodes.size());
    if (!pre_computed)
        weighted ? run_dijkstra(a) : run_bfs(a);
    for (NodeID node : nodes)
        diff.push_back(DiffData(node, node_data[node].distance, 0));
    weighted ? run_dijkstra(b) : run_bfs(b);
    for (DiffData &dd : diff)
        dd.dist_b = node_data[dd.node].distance;
}

static bool cmp_size_desc(const vector<NodeID> &a, const vector<NodeID> &b)
{
    return a.size() > b.size();
};

static void add_to_smaller(vector<NodeID> &pa, vector<NodeID> &pb, const vector<NodeID> &cc)
{
    vector<NodeID> &smaller = pa.size() <= pb.size() ? pa : pb;
    smaller.insert(smaller.begin(), cc.cbegin(), cc.cend());
}

bool Graph::get_rough_partition(Partition &p, double balance, bool disconnected)
{
    if (disconnected)
    {
        vector<vector<NodeID>> cc;
        get_connected_components(cc);
        if (cc.size() > 1)
        {
            sort(cc.begin(), cc.end(), cmp_size_desc);
            if (cc[0].size() < nodes.size() * (1 - balance/2))
            {
                for (vector<NodeID> &c : cc)
                    add_to_smaller(p.left, p.right, c);
                return true;
            }
            Graph main_cc(cc[0].begin(), cc[0].end());
            bool is_fine = main_cc.get_rough_partition(p, balance, false);
            for (NodeID node : main_cc.nodes)
                node_data[node].subgraph_id = subgraph_id;
            if (is_fine)
            {
                for (size_t i = 1; i < cc.size(); i++)
                    add_to_smaller(p.left, p.right, cc[i]);
            }
            return is_fine;
        }
    }
#ifdef NDEBUG
    NodeID a = get_furthest(random_node(), weighted_furthest).first;
#else
    NodeID a = get_furthest(nodes[0], weighted_furthest).first;
#endif
    NodeID b = get_furthest(a, weighted_furthest).first;
    vector<DiffData> diff;
    get_diff_data(diff, a, b, weighted_diff, weighted_furthest);
    sort(diff.begin(), diff.end(), DiffData::cmp_diff);
    size_t max_left = min(nodes.size() / 2, static_cast<size_t>(ceil(nodes.size() * balance)));
    size_t min_right = nodes.size() - max_left;
    if (diff[max_left - 1].diff() == diff[min_right].diff())
    {
        const int32_t center_diff_value = diff[min_right].diff();
        distance_t min_dist = infinity;
        vector<NodeID> bottlenecks;
        for (DiffData dd : diff)
            if (dd.diff() == center_diff_value)
            {
                if (dd.min() < min_dist)
                {
                    min_dist = dd.min();
                    bottlenecks.clear();
                }
                if (dd.min() == min_dist)
                    bottlenecks.push_back(dd.node);
            }
        sort(bottlenecks.begin(), bottlenecks.end());
        remove_nodes(bottlenecks);
        bool is_fine = get_rough_partition(p, balance, true);
        for (NodeID bn : bottlenecks)
        {
            add_node(bn);
            p.cut.push_back(bn);
        }
        return is_fine && p.cut.size() == bottlenecks.size();
    }
    while (diff[max_left - 1].diff() == diff[max_left].diff())
        max_left++;
    while (diff[min_right - 1].diff() == diff[min_right].diff())
        min_right--;
    for (size_t i = 0; i < diff.size(); i++)
    {
        if (i < max_left)
            p.left.push_back(diff[i].node);
        else if (i < min_right)
            p.cut.push_back(diff[i].node);
        else
            p.right.push_back(diff[i].node);
    }
    return false;
}

void Graph::min_vertex_cuts(vector<vector<NodeID>> &cuts)
{
    for (NodeID node : nodes)
        node_data[node].inflow = node_data[node].outflow = NO_NODE;
#ifndef NDEBUG
    size_t last_s_distance = 1;
#endif
    while (true)
    {
        run_flow_bfs_from_t();
        const distance_t s_distance = node_data[s].outcopy_distance;
        if (s_distance == infinity)
            break;
        vector<NodeID> path;
        vector<FlowNode> stack;
        for (Neighbor sn : node_data[s].neighbors)
        {
            if (!contains(sn.node) || node_data[sn.node].distance != s_distance - 1)
                continue;
            if (node_data[sn.node].inflow != NO_NODE)
            {
                continue;
            }
            stack.push_back(FlowNode(sn.node, false));
            while (!stack.empty())
            {
                FlowNode fn = stack.back();
                stack.pop_back();
                distance_t fn_dist = fn.outcopy ? node_data[fn.node].outcopy_distance : node_data[fn.node].distance;
                if (fn_dist == infinity)
                    continue;
                path.resize(s_distance - fn_dist - 1);
                if (fn.node == t)
                {
                    node_data[path.front()].inflow = s;
                    for (size_t path_pos = 1; path_pos < path.size(); path_pos++)
                    {
                        NodeID from = path[path_pos - 1];
                        NodeID to = path[path_pos];
                        if (node_data[to].outflow == from)
                        {
                            node_data[to].outflow = NO_NODE;
                            if (node_data[from].inflow == to)
                                node_data[from].inflow = NO_NODE;
                        }
                        else
                        {
                            node_data[from].outflow = to;
                            node_data[to].inflow = from;
                        }
                    }
                    node_data[path.back()].outflow = t;
                    stack.clear();
                    path.clear();
                    break;
                }
                if (fn.outcopy)
                    node_data[fn.node].outcopy_distance = infinity;
                else
                    node_data[fn.node].distance = infinity;
                path.push_back(fn.node);
                distance_t next_distance = fn_dist - 1;
                NodeID inflow = node_data[fn.node].inflow;
                if (inflow != NO_NODE && !fn.outcopy)
                {
                    if (node_data[inflow].outcopy_distance == next_distance)
                        stack.push_back(FlowNode(inflow, true));
                }
                else
                {
                    for (Neighbor n : node_data[fn.node].neighbors)
                    {
                        if (!contains(n.node))
                            continue;
                        if (n.node == inflow)
                        {
                            if (node_data[inflow].outcopy_distance == next_distance)
                                stack.push_back(FlowNode(inflow, true));
                        }
                        else
                        {
                            if (node_data[n.node].distance == next_distance)
                                stack.push_back(FlowNode(n.node, false));
                        }
                    }
                }
            }
        }
    }
    cuts.resize(1);
    for (NodeID node : nodes)
    {
        NodeID outflow = node_data[node].outflow;
        if (outflow != NO_NODE)
        {
            if (node_data[node].outcopy_distance < infinity)
            {
                if (node_data[node].distance == infinity)
                    cuts[0].push_back(node);
            }
            else
            {
                if (outflow == t)
                    cuts[0].push_back(node);
            }
        }
    }
#ifdef MULTI_CUT
    run_flow_bfs_from_s();
    cuts.resize(2);
    for (NodeID node : nodes)
    {
        NodeID inflow = node_data[node].inflow;
        if (inflow != NO_NODE)
        {
            if (node_data[node].distance < infinity)
            {
                if (node_data[node].outcopy_distance == infinity)
                    cuts[1].push_back(node);
            }
            else
            {
                if (inflow == s)
                    cuts[1].push_back(node);
            }
        }
    }
    if (cuts[0] == cuts[1])
        cuts.resize(1);
#endif
}

void Graph::get_connected_components(vector<vector<NodeID>> &components)
{
    components.clear();
    for (NodeID start_node : nodes)
    {
        if (!contains(start_node))
            continue;
        node_data[start_node].subgraph_id = NO_SUBGRAPH;
        components.push_back(vector<NodeID>());
        vector<NodeID> &cc = components.back();
        vector<NodeID> stack;
        stack.push_back(start_node);
        while (!stack.empty())
        {
            NodeID node = stack.back();
            stack.pop_back();
            cc.push_back(node);
            for (Neighbor n : node_data[node].neighbors)
                if (contains(n.node))
                {
                    node_data[n.node].subgraph_id = NO_SUBGRAPH;
                    stack.push_back(n.node);
                }
        }
    }
    assign_nodes();
}

void Graph::rough_partition_to_cuts(vector<vector<NodeID>> &cuts, const Partition &p)
{
    Graph left(p.left.cbegin(), p.left.cend());
    Graph center(p.cut.cbegin(), p.cut.cend());
    Graph right(p.right.cbegin(), p.right.cend());
    center.add_node(s);
    center.add_node(t);
    vector<NodeID> s_neighbors, t_neighbors;
    for (NodeID node : left.nodes)
        for (Neighbor n : node_data[node].neighbors)
            if (right.contains(n.node))
            {
                s_neighbors.push_back(node);
                t_neighbors.push_back(n.node);
            }
    util::make_set(s_neighbors);
    util::make_set(t_neighbors);
    left.remove_nodes(s_neighbors);
    for (NodeID node : s_neighbors)
        center.add_node(node);
    right.remove_nodes(t_neighbors);
    for (NodeID node : t_neighbors)
        center.add_node(node);
    for (NodeID node : left.nodes)
        for (Neighbor n : node_data[node].neighbors)
            if (center.contains(n.node))
                s_neighbors.push_back(n.node);
    for (NodeID node : right.nodes)
        for (Neighbor n : node_data[node].neighbors)
            if (center.contains(n.node))
                t_neighbors.push_back(n.node);
    util::make_set(s_neighbors);
    util::make_set(t_neighbors);
    for (NodeID node : s_neighbors)
        center.add_edge(s, node, 1, true);
    for (NodeID node : t_neighbors)
        center.add_edge(t, node, 1, true);
    center.min_vertex_cuts(cuts);
    for (NodeID node : t_neighbors)
    {
        node_data[node].neighbors.pop_back();
    }
    node_data[t].neighbors.clear();
    for (NodeID node : s_neighbors)
    {
        node_data[node].neighbors.pop_back();
    }
    node_data[s].neighbors.clear();
    assign_nodes();
}

void Graph::complete_partition(Partition &p)
{
    util::make_set(p.cut);
    remove_nodes(p.cut);
    p.left.clear(); p.right.clear();
    vector<vector<NodeID>> components;
    get_connected_components(components);
    sort(components.begin(), components.end(), cmp_size_desc);
    for (const vector<NodeID> &cc : components)
        add_to_smaller(p.left, p.right, cc);
    for (NodeID node : p.cut)
        add_node(node);
}

void Graph::create_partition(Partition &p, double balance)
{
    bool is_fine = get_rough_partition(p, balance, true);
    if (is_fine)
    {
        return;
    }
    vector<vector<NodeID>> cuts;
    rough_partition_to_cuts(cuts, p);
    p.cut = cuts[0];
    complete_partition(p);
    for (size_t i = 1; i < cuts.size(); i++)
    {
        Partition p_alt;
        p_alt.cut = cuts[i];
        complete_partition(p_alt);
        if (p.rating() < p_alt.rating())
            p = p_alt;
    }
}

void Graph::extend_on_partition(vector<CutIndex> &ci, double balance, uint8_t cut_level, const vector<NodeID> &p, [[maybe_unused]] const vector<NodeID> &cut)
{
    if (p.size() > 1)
    {
        Graph g(p.begin(), p.end());

        g.extend_cut_index(ci, balance, cut_level + 1);
    }
    else if (p.size() == 1)
    {
        ci[p[0]].cut_level = cut_level + 1;
        ci[p[0]].dist_index.push_back(ci[p[0]].dist_index[cut_level] + 1);
    }
}

void Graph::extend_cut_index(vector<CutIndex> &ci, double balance, uint8_t cut_level)
{
    if (node_count() < 2)
    {
        for (NodeID node : nodes)
        {
            ci[node].cut_level = 0;
            ci[node].dist_index.push_back(0);
        }
        return;
    }
    Partition p;
    if (cut_level < MAX_CUT_LEVEL) create_partition(p, balance);
    else  p.cut = nodes;
    for (size_t c = 0; c < p.cut.size(); c++) {
        node_data[p.cut[c]].landmark_level = p.cut.size() - c;
        ci[p.cut[c]].rank = c;
    }
    for (NodeID node : nodes)
    {

        if(node_data[node].landmark_level == 0) {
            if (cut_level == 0 ) ci[node].dist_index.push_back(0 + p.cut.size());
            else ci[node].dist_index.push_back(ci[node].dist_index[cut_level - 1] + p.cut.size());
        }
        else {
	        if (cut_level == 0) ci[node].dist_index.push_back(0 + (p.cut.size() - node_data[node].landmark_level + 1));
	        else ci[node].dist_index.push_back(ci[node].dist_index[cut_level - 1] + (p.cut.size() - node_data[node].landmark_level + 1));
        }
    }

    for (NodeID c : p.cut)
    {
        ci[c].cut_level = cut_level;
    }
    for (NodeID node : p.right) {
        ci[node].partition_ = (ci[node].partition_ << 1) | 1;
    }
    for (NodeID node: p.left) {
        ci[node].partition_ =  (ci[node].partition_ << 1)& ~1;
    }

    for (NodeID c : p.cut)
        node_data[c].landmark_level = 0;

#ifdef MULTI_THREAD
    if (nodes.size() > thread_threshold)
    {
        std::thread t_left(extend_on_partition, std::ref(ci), balance, cut_level, std::cref(p.left), std::cref(p.cut));
        extend_on_partition(ci, balance, cut_level, p.right, p.cut);
        t_left.join();
    }
    else
#endif
    {
        extend_on_partition(ci, balance, cut_level, p.left, p.cut);
        extend_on_partition(ci, balance, cut_level, p.right, p.cut);
    }
}

size_t Graph::cut_tree(std::vector<CutIndex> &ci, double balance)
{

#ifndef NDEBUG
    for (NodeID node : nodes)
        sort(node_data[node].neighbors.begin(), node_data[node].neighbors.end());
#endif
    vector<NodeID> original_nodes = nodes;
    vector<size_t> original_neighbors(node_data.size());
    for (NodeID node : nodes)
        original_neighbors[node] = node_data[node].neighbors.size();
    ci.clear();
    ci.resize(node_data.size() - 2);
    for (NodeID node : nodes)
    {
        ci[node].dist_index.reserve(32);
    }
    extend_cut_index(ci, balance, 0);
    nodes = original_nodes;
    return 0;
}

vector<NodeID> Graph::localdistance_convexneighor_comp(vector<CutIndex> &ci, std::vector<std::vector<Neighbor>>& cp, std::vector<std::vector<NodeID>>& cn)
{
    vector<NodeID> bu_nodes;
    std::vector<int> partial_rank;
    bu_nodes.reserve(nodes.size() + 1);
    partial_rank.resize(node_data.size());
    cn.resize(node_data.size());
    cp.resize(node_data.size());

    auto cp_rank = [&partial_rank](Neighbor a, Neighbor b) -> bool
    {
        if(partial_rank[a.node] > partial_rank[b.node]) return true;
        if(partial_rank[a.node] == partial_rank[b.node] && a.distance < b.distance) return true;
        return false;
    };

    auto bu_cmp = [&partial_rank](NodeID a, NodeID b) -> bool
    {
        return partial_rank[a] > partial_rank[b];
    };

    for (NodeID node : nodes) {
        bu_nodes.push_back(node);
        partial_rank[node] = ci[node].dist_index[ci[node].cut_level];
        partial_rank[node]--;
        ci[node].distances.resize(partial_rank[node], infinity);
    }

    for (NodeID node :  bu_nodes) {
        for (Neighbor &n : node_data[node].neighbors) {
            if (partial_rank[n.node] < partial_rank[node]) {
                cp[node].push_back(Neighbor(n.node, n.distance));
                ci[node].distances[partial_rank[n.node]] = n.distance;
            }
        }
    }

    std::sort(bu_nodes.begin(), bu_nodes.end(), bu_cmp);
    for (NodeID node : bu_nodes)
    {
        util::make_set(cp[node], cp_rank);
        for (size_t i = 0; i + 1 < cp[node].size(); i++) {
            for (size_t j = i + 1; j < cp[node].size(); j++) {
                distance_t weight = cp[node][i].distance + cp[node][j].distance;
                if(weight < ci[cp[node][i].node].distances[partial_rank[cp[node][j].node]]) {
                    cp[cp[node][i].node].push_back(Neighbor(cp[node][j].node, weight));
                    ci[cp[node][i].node].distances[partial_rank[cp[node][j].node]] = weight;
                } else if(weight == ci[cp[node][i].node].distances[partial_rank[cp[node][j].node]]) {
		            cp[cp[node][i].node].push_back(Neighbor(cp[node][j].node, weight));
		        }
            }
        }
        for (Neighbor cp_: cp[node]) cn[cp_.node].push_back(node);
    }

    for(auto it = bu_nodes.rbegin(); it != bu_nodes.rend(); it++) {
        for(Neighbor cp_: cp[*it]) {
            for(size_t anc = 0; anc < partial_rank[cp_.node]; anc++) {
	            distance_t dist = cp_.distance + ci[cp_.node].distances[anc];
	            if(dist < ci[*it].distances[anc]) ci[*it].distances[anc] = dist;
	        }
        }
        ci[*it].distances.push_back(0);
    }
    return bu_nodes;
}

vector<pair<distance_t,distance_t>> Graph::distances() const
{
    vector<pair<distance_t,distance_t>> d;
    for (const Node &n : node_data)
        d.push_back(pair(n.distance, n.outcopy_distance));
    return d;
}

vector<pair<NodeID,NodeID>> Graph::flow() const
{
    vector<pair<NodeID,NodeID>> f;
    for (const Node &n : node_data)
        f.push_back(pair(n.inflow, n.outflow));
    return f;
}

NodeID Graph::random_node() const
{
    return nodes[rand() % nodes.size()];
}

void read_graph(Graph &g, istream &in)
{
    uint32_t n, m;
    in >> n >> m;
    g.resize(n);
    char line_id;
    uint32_t v, w, d;

    while (in >> line_id) {
        switch (line_id)
        {
        case 'p':
            in.ignore(3);
            in >> v;
            in.ignore(1000, '\n');
            g.resize(v);
            break;
        case 'a':
            in >> v >> w >> d;
            g.add_edge(v, w, d, true);
            break;
        default:
            in.ignore(1000, '\n');
        }
    }
    g.remove_isolated();
}


}