
#include <cstdint>
#include <vector>
#include <queue>
#include <cassert>

#include "CT.h"
#include <fstream>



using namespace  CT;
namespace CTLD {
    typedef uint32_t NodeID;
    typedef uint32_t SubgraphID;
    typedef uint32_t distance_t;
    const distance_t infinity = UINT32_MAX >> 1;

    struct linked_node {
        linked_node* prev_nn;
        linked_node* next_nn;
        linked_node* prev_list_pos;
        linked_node* next_list_pos;

        NodeID node_id;
        NodeID parent;
        distance_t dist;
        linked_node() : prev_nn(nullptr), next_nn(nullptr), prev_list_pos(nullptr), next_list_pos(nullptr), node_id(0), dist(infinity) {}
        void clear() {
            prev_nn = nullptr;
            next_nn = nullptr;
            prev_list_pos = nullptr;
            next_list_pos = nullptr;
            node_id = 0;
            parent = 0;
            dist = infinity;
        }
    };


struct Element {
        distance_t dist;
        NodeID id;
        Element(distance_t _dist, NodeID _id) {
            dist = _dist;
            id = _id;
        }
        bool operator<(const Element& other) const {
            return dist < other.dist;
        }
    };
    struct PT{
        int dis;
        NodeID x;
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

    struct BU{
        int level;
        int x;
        BU(){
        }
        BU(int _level, int _x){
            level = _level;
            x = _x;
        }
        bool operator<(const BU& _bu) const {
            if (level == _bu.level)
                return x > _bu.x;
            return level < _bu.level;
        }
    };

    struct LKNN {
            int MAX_K = 10;
            int c_q = 0;
            std::vector<bool> candidates;
            std::vector<int> node_num;
            std::vector<linked_node*> lknn_list;
            std::vector<linked_node*> lknn_list_tail;
            std::vector<int> visited_;
            std::vector<distance_t> tmp_dist;
            std::vector<std::vector<NodeID>> ancs;
            std::vector<std::vector<NodeID>> cp;
            std::vector<std::vector<NodeID>> cn;
            std::vector<linked_node*> node_link_recorder;
            std::vector<linked_node*> node_link_recorder_head;
            ~LKNN() {
        for (linked_node* head : lknn_list) {
        while (head != nullptr) {
            linked_node* temp = head;
            head = head->next_nn;
            delete temp;
        }
    }
        lknn_list.clear();
        lknn_list_tail.clear();
        node_link_recorder.clear();
        node_link_recorder_head.clear();
    }

        LKNN(const int n, const int height, FILE* object_file);
        void lknn_inference(ContractionIndex &con_index, std::vector<NodeID> bottom_up_nodes);
        void local_nn_inference(NodeID v, std::vector<NodeID>down_neighbors, ContractionIndex &con_index);
        std::vector<NodeID> query_heap(NodeID v, int k, ContractionIndex &con_index);
        void write_knn(const std::string& filename, int n);
        void read_knn(const std::string& filename, ContractionIndex &index);
        void insert_candidate(NodeID new_node, ContractionIndex &index);
        void delete_candidate(NodeID node, ContractionIndex &index, size_t height);
        void delete_lknn_list(linked_node* old_node, NodeID anc);
        void insert_lknn_list(linked_node* new_node, ContractionIndex &index, distance_t dist);
        void insert_node_link_for_insert(linked_node* new_node);
        void insert_node_link(linked_node* old_node, NodeID anc, ContractionIndex& index, size_t cut_leve);
        void delete_lknn_list_for_insert(linked_node* old_node);
        void delete_node_link(linked_node* old_node);
        PT find_next(NodeID v, ContractionIndex &con_index);
        void insert_lknn_list_for_delete(linked_node* node, NodeID anc);
        linked_node* insert_nn(NodeID nn_id, NodeID node, ContractionIndex &index);
        friend      ContractionIndex;
    };
};
