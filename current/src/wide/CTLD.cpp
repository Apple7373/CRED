#include "CTLD.h"
#include <set>

#include <iostream>
#include <sys/time.h>
#include <fstream>

#include "util.h"
#include <complex>

using namespace CTLD;
using namespace util;



bool cmp(std::pair<distance_t, NodeID>& a,
        std::pair<distance_t, NodeID>& b)
{
    if (a.first == b.first) return a.second < b.second;
    return a.first < b.first;
}

bool cmp_pt(CTLD::PT& a,
        CTLD::PT& b)
{
    if (a.dis == b.dis) return a.x < b.x;
    return a.dis < b.dis;
}

LKNN::LKNN(const int n, const int height, FILE* object_file) {
    if (! object_file) {
        std::cerr << "Failed to open file." << std::endl;
        exit(EXIT_FAILURE);
    }
    candidates.resize(n);
    ancs.clear();
    ancs.resize(n);
    NodeID node_id;
    int num_obj;
    fscanf(object_file, "%d", &num_obj);
    std::cout << "object number: " << num_obj << std::endl;
    while (fscanf(object_file, "%d", &node_id) == 1) {
        candidates[node_id] = true;
    }


    lknn_list.resize(n);
    lknn_list_tail.resize(n);
    //cp.resize(n);
    node_num.resize(n);
    visited_.resize(n);
    tmp_dist.resize(n);
    cn.resize(n);
    node_link_recorder.resize(n);
    node_link_recorder_head.resize(n);
}


void LKNN::write_knn(const std::string& filename, int n) {
    std::ofstream os(filename);

    os << '{' << std::endl;

    for (int node = 1; node <= n; node++) {
        os << node << ": ";
        os << "[";
        bool first = true;
        linked_node* curr = lknn_list[node];
        int count = 0;
        while (curr != nullptr) {
            if (! first) os << ",";

            os << curr->node_id;
            first = false;
            curr = curr->next_nn;
            count++;
        }
        if (count != node_num[node]) std::cout << "Incorrect knn number when writing" << std::endl;
        os << "]";
        os << "," ;
        os << "[";
        first = true;
        for (NodeID up : cn[node]) {
            if (! first) os << ",";
            os  << up;
            first = false;
        }
        os << "]";
        os << std::endl;
    }
    os << "}" << std::endl;
    os.close();
    std::cout << "KNN data written to " << filename << std::endl;
}

void LKNN::read_knn(const std::string& filename, ContractionIndex &index) {
    std::ifstream is(filename);
    if (!is.is_open()) {
        std::cerr << "Error: Unable to open file for reading KNN!" << std::endl;
        exit(1);
    }
    std::string line;
    while (std::getline(is, line)) {
        if (line.empty() || line[0] == '{') continue;
        if (line[0] == '}') break;
        std::istringstream iss(line);
        NodeID node;
        char colon;
        iss >>  node  >> colon;
        char bracket;
        iss >> bracket; // [
        int num = 0;
        if (iss.peek()  != ']') {
            NodeID neighbor;
            while (true) {
                iss >> neighbor;
                insert_nn(neighbor,  node, index);
                num++;
                iss >> bracket;
                if (bracket == ']') {
                    break;
                }
            }
            iss >> bracket;
        } else {
            iss >> bracket >> bracket;
        }
        node_num[node] = num;
        iss >> bracket; // [
        bool stop = false;
        stop = false;
        if (iss.peek() == ']') {
            iss >> bracket;
            stop = true;
        }
        while (! stop) {
            NodeID down;
            char comma;
            iss >> down;
            cn[node].push_back(down);
            iss >> comma;
            if (comma == ']') break;
        }
    }
    is.close();
}


linked_node* LKNN::insert_nn(NodeID nn_id, NodeID node, ContractionIndex &index)  {
    linked_node* new_linked_node = new linked_node;
    new_linked_node->dist = index.get_local_distance(nn_id, node);
    new_linked_node->node_id = nn_id;
    new_linked_node->parent = node;
    new_linked_node->next_nn = nullptr;
    new_linked_node->prev_nn = nullptr;
    new_linked_node->next_list_pos = nullptr;
    new_linked_node->prev_list_pos = nullptr;
    if (lknn_list[node] == nullptr) {
        lknn_list[node] = new_linked_node;
        lknn_list_tail[node] = new_linked_node;

    }
    else {
        new_linked_node->prev_nn = lknn_list_tail[node];
        lknn_list_tail[node]->next_nn = new_linked_node;
        lknn_list_tail[node] = new_linked_node;
    }

    if (node_link_recorder_head[nn_id] == nullptr) {
        node_link_recorder[nn_id] = new_linked_node;
        node_link_recorder_head[nn_id] = new_linked_node;
    }
    else {
        linked_node* curr_recorder = node_link_recorder_head[nn_id];
        uint8_t node_level = index.labels[node].cut_index.cut_level();
        if (index.labels[curr_recorder->parent].cut_index.cut_level() <= node_level) {
            curr_recorder->prev_list_pos = new_linked_node;
            new_linked_node->next_list_pos = curr_recorder;

            node_link_recorder_head[nn_id] = new_linked_node;
        }
        else {
            while (curr_recorder != nullptr) {
                if (index.labels[curr_recorder->parent].cut_index.cut_level() <= node_level) {
                    curr_recorder->prev_list_pos->next_list_pos = new_linked_node;
                    new_linked_node->prev_list_pos = curr_recorder->prev_list_pos;
                    curr_recorder->prev_list_pos = new_linked_node;
                    new_linked_node->next_list_pos = curr_recorder;

                    break;
                }
                if (curr_recorder->next_list_pos == nullptr) {
                    curr_recorder->next_list_pos = new_linked_node;
                    new_linked_node->prev_list_pos = curr_recorder;
                    node_link_recorder[nn_id] = new_linked_node;
                    break;
                }
                curr_recorder = curr_recorder->next_list_pos;
            }

        }

    }

    return new_linked_node;
}

void LKNN::insert_lknn_list(linked_node* new_node, ContractionIndex& index, distance_t dist) {
    NodeID anc = new_node->parent;

    if (lknn_list[anc] == nullptr) {
        lknn_list[anc] = new_node;
        lknn_list_tail[anc] = new_node;
        return;
    }

    if (new_node->dist < lknn_list[anc]->dist) {
        new_node->next_nn = lknn_list[anc];
        lknn_list[anc]->prev_nn = new_node;
        lknn_list[anc] = new_node;
        return;
    }

    linked_node* curr = lknn_list_tail[anc];
    while (curr != nullptr) {
        if (curr->dist <= new_node->dist) {
            new_node->prev_nn = curr;
            new_node->next_nn = curr->next_nn;

            if (curr->next_nn != nullptr) {
                curr->next_nn->prev_nn = new_node;
            } else {
                lknn_list_tail[anc] = new_node;
            }

            curr->next_nn = new_node;
            return;
        }
        curr = curr->prev_nn;
    }

    assert(false);
}



void LKNN::insert_node_link_for_insert(linked_node* new_node) {
    if (node_link_recorder[new_node->node_id] == nullptr) {
        node_link_recorder[new_node->node_id] = new_node;
        node_link_recorder_head[new_node->node_id] = new_node;
        return;
    }
    linked_node* tail_node = node_link_recorder[new_node->node_id];
    tail_node->next_list_pos = new_node;
    new_node->prev_list_pos = tail_node;
    node_link_recorder[new_node->node_id] = new_node;
}

void LKNN::delete_lknn_list_for_insert(linked_node* old_node) {
    NodeID anc = old_node->parent;
    if (old_node->next_nn == nullptr && old_node->prev_nn == nullptr) {
        lknn_list_tail[anc] = nullptr;
        lknn_list[anc] = nullptr;
        return;
    }

    old_node->prev_nn->next_nn = nullptr;
    lknn_list_tail[anc] = old_node->prev_nn;
}

void LKNN::delete_node_link(linked_node* old_node) {
    NodeID old_node_id = old_node->node_id;
    if (old_node->prev_list_pos == nullptr && old_node->next_list_pos == nullptr) {
        node_link_recorder_head[old_node_id] = nullptr;
        node_link_recorder[old_node_id] = nullptr;
    }
    else if (old_node->prev_list_pos == nullptr) {
        node_link_recorder_head[old_node_id] = old_node->next_list_pos;
        old_node->next_list_pos->prev_list_pos = nullptr;
    }
    else if (old_node->next_list_pos == nullptr) {
        old_node->prev_list_pos->next_list_pos = nullptr;
        node_link_recorder[old_node_id] = old_node->prev_list_pos;
    }
    else {
        old_node->prev_list_pos->next_list_pos = old_node->next_list_pos;
        old_node->next_list_pos->prev_list_pos = old_node->prev_list_pos;
    }
    old_node->prev_list_pos = nullptr;
    old_node->next_list_pos = nullptr;
}




void LKNN::insert_candidate(NodeID new_node, ContractionIndex &index) {

    if (candidates[new_node]) return;
    candidates[new_node] = true;
    uint8_t cl = index.labels[new_node].cut_index.cut_level();
    uint64_t p = index.labels[new_node].cut_index.partition();
    uint64_t ap = p;

    for (int i = index.labels[new_node].rank; i >= 0; i--) {
        NodeID curr = index.local_cut_tree[cl][ap][i];
        distance_t dist = index.get_local_distance(new_node, curr);
        if (node_num[curr] >= MAX_K && dist >= lknn_list_tail[curr]->dist) continue;
        if (node_num[curr] < MAX_K) {
            linked_node* new_nn = new linked_node;
            new_nn->node_id = new_node;
            new_nn->parent = curr;
            new_nn->dist = dist;
            insert_lknn_list(new_nn, index, dist);
            insert_node_link_for_insert(new_nn);
            node_num[curr]+=1;
        } else {
            linked_node* last_nn = lknn_list_tail[curr];
            delete_lknn_list_for_insert(last_nn);
            delete_node_link(last_nn);
            last_nn->clear();
            last_nn->dist = dist;
            last_nn->node_id = new_node;
            last_nn->parent = curr;
            insert_lknn_list(last_nn, index, dist);
            insert_node_link_for_insert(last_nn);
        }
    }
    for (int tcl = cl - 1; tcl >= 0; tcl--) {
        if (tcl != 0) ap = ap >> 1;
        else ap = 0;
        auto& vec = index.local_cut_tree[tcl][ap];

        for (auto it = vec.rbegin(); it != vec.rend(); ++it) {
            NodeID curr = *it;
            if (curr == 0) continue;
            distance_t dist = index.get_local_distance(new_node, curr);
            if (node_num[curr] >= MAX_K && dist >= lknn_list_tail[curr]->dist) continue;
            if (node_num[curr] < MAX_K) {
                linked_node* new_nn = new linked_node;
                new_nn->node_id = new_node;
                new_nn->parent = curr;
                new_nn->dist = dist;
                insert_lknn_list(new_nn, index, dist);
                insert_node_link_for_insert(new_nn);
                node_num[curr]+=1;
            } else {
                linked_node* last_nn = lknn_list_tail[curr];
                delete_lknn_list_for_insert(last_nn);
                delete_node_link(last_nn);
                last_nn->clear();
                last_nn->dist = dist;
                last_nn->node_id = new_node;
                last_nn->parent = curr;
                insert_lknn_list(last_nn, index, dist);
                insert_node_link_for_insert(last_nn);
            }
        }

    }

}


CTLD::PT LKNN::find_next(NodeID v, ContractionIndex &con_index) {
    c_q++;
    int mark = c_q;
    linked_node* nn = lknn_list[v];
    while (nn != nullptr) {
        visited_[nn->node_id] = mark;
        nn = nn->next_nn;
    }
    distance_t min_dist = infinity;
    NodeID min_node = 0;
    for (NodeID nei: cn[v]) {
        linked_node* iter = lknn_list[nei];
        while (iter != nullptr) {
            NodeID nn = iter->node_id;
            if (visited_[nn] != mark && candidates[nn]) {
                distance_t dist = con_index.get_local_distance(nei, v) + iter->dist;
                dist = std::min(dist, con_index.get_local_distance(nn, v));
                if (min_dist > dist) {
                    min_dist = dist;
                    min_node = nn;
                }
                break;
            }
            iter = iter->next_nn;
        }
    }
    return PT(min_dist, min_node);
}

void LKNN::local_nn_inference(NodeID v, std::vector<NodeID> cn, ContractionIndex &con_index) {
    c_q++;
    int mark = c_q;
    std::priority_queue<PT> Q;
    while (! Q.empty()) {Q.pop();}
    std::vector<std::pair<distance_t, NodeID>> lknn_can;
    lknn_can.clear();

    if (candidates[v]) {
        lknn_can.emplace_back(0, v);
        visited_[v] =  mark;
    }
    std::vector<linked_node*> iter;
    iter.clear();
    for (int i = 0; i < cn.size(); i++) {
        NodeID nei = cn[i];
        iter.push_back(lknn_list[nei]);
        while (iter[i] != nullptr) {
            NodeID nn = iter[i]->node_id;

            if (visited_[nn] != mark) {
                distance_t dist = con_index.get_local_distance(nei, v) + con_index.get_local_distance(iter[i]->node_id, iter[i]->parent);
                dist = std::min(dist, con_index.get_local_distance(nn, v));
                
                Q.push(PT(dist, i));
                break;
            }

            iter[i] = iter[i]->next_nn;
        }
    }
    int k = MAX_K;
    
    while(lknn_can.size() < k) {
        if (Q.empty()) break;

        PT pt = Q.top();
        Q.pop();
        NodeID down_nei = cn[pt.x];
        if (visited_[iter[pt.x]->node_id] == mark) {
            iter[pt.x] = iter[pt.x]->next_nn;
            while (iter[pt.x] != nullptr) {
                NodeID nn = iter[pt.x]->node_id;
                if (visited_[nn] != mark) {
                    distance_t dist = con_index.get_local_distance(down_nei, v) + con_index.get_local_distance(iter[pt.x]->node_id, iter[pt.x]->parent);
                    dist = std::min(dist, con_index.get_local_distance(nn, v));
                    Q.push(PT(dist, pt.x));
                    break;
                }
                else {iter[pt.x] = iter[pt.x]->next_nn;}
            }
            continue;
        }
        visited_[iter[pt.x]->node_id] = mark;
        lknn_can.emplace_back(pt.dis, iter[pt.x]->node_id);
        //lknn_can.push_back(pt);
        iter[pt.x] = iter[pt.x]->next_nn;
        while (iter[pt.x] != nullptr) {
            NodeID nn = iter[pt.x]->node_id;
            if (visited_[nn] != mark) {
                distance_t dist = con_index.get_local_distance(down_nei, v) + con_index.get_local_distance(iter[pt.x]->node_id, iter[pt.x]->parent);;
                dist = std::min(dist, con_index.get_local_distance(nn, v));
                Q.push(PT(dist, pt.x));
                break;
            }
            else {iter[pt.x] = iter[pt.x]->next_nn;}
        }
    }



    int size = lknn_can.size();
    if (size == 0) {
        node_num[v] = 0;
        return;
    }
    //auto before = lknn_can;
    std::sort(lknn_can.begin(), lknn_can.end(), cmp);

    //if (before != lknn_can) {
    //    std::cout << "changed after sort" << std::endl;
    //}
    //size = std::min(size, MAX_K);
    //lknn_can.resize(size);

    linked_node* prev = nullptr;
    for (auto nn : lknn_can) {
        linked_node* ln = new linked_node;
        ln->node_id = nn.second;
        ln->parent = v;
        ln->prev_nn = prev;
        if (prev != nullptr) prev->next_nn = ln;
        else lknn_list[v] = ln;
        prev = ln;
        lknn_list_tail[v] = ln;
    }
    node_num[v] = size;

}



void LKNN::lknn_inference(ContractionIndex &con_index, std::vector<NodeID> bottom_up_nodes) {
    int count = 0;
    size_t height = con_index.height();
    for (int cl = height; cl >= 0; cl --) {
        for (auto par : con_index.local_cut_tree[cl]) {
            for (auto node = par.second.rbegin(); node != par.second.rend();++ node) {
                count++;
                local_nn_inference(*node, cn[*node], con_index);
            }
        }
    }


}

struct SearchNode
{
    distance_t distance;
    int anc_idx;
    NodeID node_id;
    SearchNode(distance_t d, int idx, NodeID nid)
        : distance(d), anc_idx(idx), node_id(nid) {}

    bool operator<(const SearchNode& other) const {
        if (distance != other.distance) {
            return distance > other.distance;      // min distance first
        }
        return node_id > other.node_id;            // smaller node id first
    }
};


std::vector<NodeID> LKNN::query_heap(NodeID v, const int k, ContractionIndex &con_index) {
    c_q++;
    uint8_t cl = con_index.labels[v].cut_index.cut_level();
    distance_t max_dist = infinity;
    std::priority_queue<SearchNode> minHeap;
    std::vector<NodeID> results;
    results.clear();
    std::vector<linked_node*> iter;
    iter.clear();
    if (node_num[v] >= k) {
        max_dist = lknn_list_tail[v]->dist;
    }

    uint64_t partition = con_index.labels[v].cut_index.partition();
    uint64_t ap = partition;
    int count = 0;
    for (int tree_level_c = cl; tree_level_c >= 0; tree_level_c--) {
        if (tree_level_c == cl) ap = ap;
        else if (tree_level_c != 0) ap = ap >> 1;
        else ap = 0;
        if (tree_level_c != cl) {
            for (NodeID anc : con_index.local_cut_tree[tree_level_c][ap]) {
                linked_node* cur =  lknn_list[anc];
                if (anc == 0) break;
                if (node_num[anc] == 0 || lknn_list[anc] == nullptr ) continue;
                count++;
                tmp_dist[anc] = con_index.get_local_distance(v, anc);
                distance_t first_d = tmp_dist[anc] + lknn_list[anc]->dist;
                if (max_dist >= first_d) {
                    minHeap.push(SearchNode(first_d, iter.size(), lknn_list[anc]->node_id));
                    iter.push_back(lknn_list[anc]);
                    if (node_num[anc] == k) {
                        distance_t d = tmp_dist[anc] + lknn_list_tail[anc]->dist;
                        max_dist = std::min(d, max_dist);
                    }
                 }
            }
        } else {
            for (int i = 0; i <= con_index.labels[v].rank; i++) {
                NodeID anc = con_index.local_cut_tree[tree_level_c][ap][i];
                if (anc == 0) break;
                if (node_num[anc] == 0 || lknn_list[anc] == nullptr ) continue;
                count++;
                tmp_dist[anc] = con_index.get_local_distance(v, anc);
                distance_t first_d = tmp_dist[anc] + lknn_list[anc]->dist;
                if (max_dist >= first_d) {
                    minHeap.push(SearchNode(first_d, iter.size(), lknn_list[anc]->node_id));
                    iter.push_back(lknn_list[anc]);
                    if (node_num[anc] == k) {
                        distance_t d = tmp_dist[anc] + lknn_list_tail[anc]->dist;
                        max_dist = std::min(d, max_dist);
                    }
                }
            }
        }
    }


    if (minHeap.empty()) return results;
    while (results.size() < k && !minHeap.empty()) {
        SearchNode r = minHeap.top();
        minHeap.pop();
    
        int idx = r.anc_idx;
        NodeID nn = r.node_id;
    
        if (visited_[nn] != c_q) {
            results.push_back(nn);
            visited_[nn] = c_q;
        }
        
        iter[idx] = iter[idx]->next_nn;
    
        while (iter[idx] != nullptr && visited_[iter[idx]->node_id] == c_q) {
            iter[idx] = iter[idx]->next_nn;
        }
    
        if (iter[idx] != nullptr) {
            NodeID anc = iter[idx]->parent;
            distance_t dist = tmp_dist[anc] + iter[idx]->dist;
            minHeap.push(SearchNode(dist, idx, iter[idx]->node_id));
        }
    }
    return results;
}


void LKNN::delete_candidate(NodeID delete_node, ContractionIndex &index, size_t height) {
    if (! candidates[delete_node]) return;
    candidates[delete_node] = false;
    linked_node* curr_anc = node_link_recorder_head[delete_node];
    std::vector<NodeID> can;

    while (curr_anc != nullptr) {
        linked_node* next_node = curr_anc->next_list_pos;
        NodeID anc = curr_anc->parent;
        delete_lknn_list(curr_anc, anc);
        node_num[anc]--;
        delete curr_anc;
        PT pt = find_next(anc, index);
        if (pt.dis != infinity) {
            node_num[anc]++;
            linked_node* new_nn = new linked_node;
            new_nn->node_id =pt.x;
            new_nn->parent = anc;
            new_nn->dist = pt.dis;
            insert_lknn_list_for_delete(new_nn, anc);
            const size_t cut_level = index.labels[anc].cut_index.cut_level();
            insert_node_link(new_nn, anc, index, cut_level);
        }
        curr_anc = next_node;
    }

    node_link_recorder[delete_node] = nullptr;
    node_link_recorder_head[delete_node] = nullptr;
}

void LKNN::insert_node_link(linked_node* old_node, NodeID anc, ContractionIndex& index, size_t cut_level) {
    NodeID new_node_id = old_node->node_id;
    old_node->next_list_pos = nullptr;
    old_node->prev_list_pos = nullptr;
    int old_rank = index.labels[old_node->parent].rank;
    if (node_link_recorder_head[new_node_id] == nullptr) {
        node_link_recorder_head[new_node_id] = old_node;
        node_link_recorder[new_node_id] = old_node;
        return;
    }
    linked_node* prev_node = nullptr;
    linked_node* curr = node_link_recorder_head[new_node_id];
    while (curr != nullptr) {
        size_t curr_cut_level = index.labels[curr->parent].cut_index.cut_level();
        int curr_rank = index.labels[curr->parent].rank;
        bool should_insert_before =
        (curr_cut_level < cut_level) ||
        (curr_cut_level == cut_level && old_rank > curr_rank);
        
        if (should_insert_before) {
            old_node->prev_list_pos = prev_node;
            old_node->next_list_pos = curr;
    
            curr->prev_list_pos = old_node;
    
            if (prev_node != nullptr) {
                prev_node->next_list_pos = old_node;
            } else {
                node_link_recorder_head[new_node_id] = old_node;
            }
            return;
        }
    
        prev_node = curr;
        curr = curr->next_list_pos;
    }

    if (curr == nullptr) {
        node_link_recorder[new_node_id]->next_list_pos = old_node;
        old_node->prev_list_pos = node_link_recorder[new_node_id];
        old_node->next_list_pos = nullptr;
        node_link_recorder[new_node_id] = old_node;
    }
}

void LKNN::insert_lknn_list_for_delete(linked_node* node, NodeID anc) {

    if (lknn_list_tail[anc] == nullptr) {
        lknn_list_tail[anc] = node;
        lknn_list[anc] = node;
        return;
    }
    linked_node* tail_node = lknn_list_tail[anc];
    tail_node->next_nn = node;
    node->prev_nn = tail_node;
    lknn_list_tail[anc] = node;

}

void LKNN::delete_lknn_list(linked_node* old_node, NodeID anc) {
    if (old_node->next_nn == nullptr && old_node->prev_nn == nullptr) {
        lknn_list_tail[anc] = nullptr;
        lknn_list[anc] = nullptr;
        return;
    }
    if (old_node->next_nn == nullptr) {
        lknn_list_tail[anc] = old_node->prev_nn;
        lknn_list_tail[anc]->next_nn = nullptr;
    }
    else if (old_node->prev_nn == nullptr) {
        lknn_list[anc] = old_node->next_nn;
        lknn_list[anc]->prev_nn = nullptr;
    }
    else {
        linked_node* prev = old_node->prev_nn;
        linked_node* next = old_node->next_nn;
        old_node->next_nn->prev_nn = prev;
        old_node->prev_nn->next_nn = next;
    }

    old_node->prev_nn = nullptr;
    old_node->next_nn = nullptr;
}






