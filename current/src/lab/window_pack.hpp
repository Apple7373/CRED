#pragma once
#include "monotone_pack.hpp"
namespace lab::window_pack {
using List=vector<V>;
using Four=array<uint8_t,4>;
struct Slice{
    V start=0;
    Four offset{};
};
struct Pattern{
    V count=0;
    Four a{},b{};
};
// Canonical order of the lanes is increasing on the left. Both windows
// start at an actual selected column. Unused lanes repeat a real pair.
struct Patterns{
    static constexpr V limit=97;
    array<Pattern,limit> table{};
    array<V,2048> code{};
    static V key(const Pattern& p){
        V left=0,right=0;
        for(V k=0;k<p.count;++k){left|=1u<<p.a[k];right|=V(p.b[k])<<(k*2);}
        return (left>>1)*256u+right;
    }
    Patterns(){
        code.fill(UINT32_MAX);
        V count=0;
        for(V left=1;left<16;left+=2)for(V right=1;right<16;right+=2){
            if(popcount(left)!=popcount(right))continue;
            Pattern z;V i=0,j=0;
            for(V k=0;k<4;++k){
                if(left>>k&1)z.a[i++]=k;
                if(right>>k&1)z.b[j++]=k;
            }
            z.count=i;
            do{
                if(count>=limit)throw logic_error("too many lane patterns");
                auto addr=key(z);
                if(addr>=code.size()||code[addr]!=UINT32_MAX)throw logic_error("ambiguous lane pattern");
                table[count]=z;code[addr]=count++;
            }while(next_permutation(z.b.begin(),z.b.begin()+j));
        }
        check(count==limit,"missing lane patterns");
    }
    V encode(Four a,Four b,V n)const{
        if(!n||n>4)throw invalid_argument("window size");
        V u=0,v=0;
        for(V i=0;i<n;++i){
            if(a[i]>=4||b[i]>=4||(u>>a[i]&1)||(v>>b[i]&1))throw invalid_argument("invalid injection");
            u|=1u<<a[i];v|=1u<<b[i];
            for(V j=i;j&&a[j]<a[j-1];--j){swap(a[j],a[j-1]);swap(b[j],b[j-1]);}
        }
        if(!(u&v&1))throw invalid_argument("both windows must touch offset zero");
        V res=code.at(key(Pattern{n,a,b}));
        if(res>=limit)throw logic_error("missing lane injection");
        return res;
    }
};
inline const Patterns& patterns(){static const Patterns p;return p;}
// A requirement of size <=4 needs a window spanning its elements, in
// ANY order and with gaps. Longer ones keep their common exact order.
inline bool locate(const List& row,const List& r,Slice& out){
    if(r.empty())throw invalid_argument("empty window");
    if(r.size()>4){
        auto it=search(row.begin(),row.end(),r.begin(),r.end());
        if(it==row.end())return false;
        out.start=it-row.begin();return true;
    }
    Four t{};const V goal=(1u<<r.size())-1;
    for(V i=0;i<row.size();++i){
        if(row[i]<r.front()||row[i]>r.back())continue;
        for(V j=0;j<r.size();++j)if(r[j]==row[i]){
            V hit=1u<<j;t[j]=0;
            for(V z=1;z<4&&i+z<row.size();++z){
                V x=row[i+z];
                for(V k=0;k<r.size();++k)if(!(hit>>k&1)&&x==r[k]){hit|=1u<<k;t[k]=z;break;}
            }
            if(hit==goal){out={i,t};return true;}
            break;
        }
    }
    return false;
}
struct Packing{
    List tape;
    vector<Slice> place;
    V fixed=0,mandatory=0,unique=0,bound=0,adjacency=0,selected=0;
    // Lower bound from distinct local subsets. One occurrence of a hub can
    // lie in at most s*C(3,s-1) distinct s-subsets of span at most three.
    // Long requests additionally force a unique predecessor and successor
    // at the immediate left and right. Counting each required subset at
    // its rightmost occurrence gives a second, independent total bound.
    static V degree(const vector<List>& inputs,V n){
        vector<array<V,5>> use(n);
        set<List> all;
        array<V,5> groups{};
        vector<array<set<V>,2>> adj(n);
        for(auto& w:inputs){
            if(w.size()>4)for(V k=1;k<w.size();++k){
                adj[w[k-1]][1].insert(w[k]);adj[w[k]][0].insert(w[k-1]);
            }
            for(V i=0;i<w.size();++i){
                V width=min<V>(4,w.size()-i);
                for(V mask=1;mask<(1u<<width);mask+=2){
                    List set;
                    for(V k=0;k<width;++k)if(mask>>k&1)set.push_back(w[i+k]);
                    if(all.insert(set).second){
                        ++groups[set.size()];for(V h:set)++use[h][set.size()];
                    }
                }
            }
        }
        constexpr V cap[]={0,1,6,9,4};
        V sum=0;
        for(V i=0;i<n;++i){
            V copies=max(adj[i][0].size(),adj[i][1].size());
            for(V j=1;j<=4;++j)copies=max(copies,(use[i][j]+cap[j]-1)/cap[j]);
            sum+=copies;
        }
        // For L>=3 the maxima are L, 3L-6, 3L-8 and L-3.
        if(groups[2])sum=max(sum,groups[2]==1?V(2):(groups[2]+8)/3);
        if(groups[3])sum=max(sum,(groups[3]+10)/3);
        if(groups[4])sum=max(sum,groups[4]+3);
        return sum;
    }
    // Grow from the long part of the row. Every new short requirement
    // must end at the latest appended atom on first becoming covered.
    static List grow(List prefix,const vector<List>& shortSet,V n,V mode){
        vector<List> fan(n);List count(n);
        for(V j=0;j<shortSet.size();++j)for(V h:shortSet[j]){fan[h].push_back(j);++count[h];}
        vector<char> seen(shortSet.size());V left=seen.size();
        List row;row.reserve(prefix.size()+shortSet.size()*3);
        auto commit=[&](V h){
            row.push_back(h);
            for(V j:fan[h])if(!seen[j]){
                auto& w=shortSet[j];bool ok=true;
                for(V x:w){
                    auto begin=row.end()-min<size_t>(4,row.size());
                    if(find(begin,row.end(),x)==row.end()){ok=false;break;}
                }
                if(ok){seen[j]=true;--left;for(V x:w)--count[x];}
            }
        };
        if(mode&1)reverse(prefix.begin(),prefix.end());
        for(V h:prefix)commit(h);
        auto missing=[&](const List& w,array<V,4>& add){
            for(V room=1;room<=w.size();++room){
                auto first=row.end()-min<size_t>(row.size(),4-room);
                V k=0;
                for(V x:w)if(find(first,row.end(),x)==row.end())add[k++]=x;
                if(k<=room)return k;
            }
            throw logic_error("no short extension");
        };
        while(left){
            array<V,4> best{},part{};
            V y=UINT32_MAX,take=0;
            array<int,4> reward={-1,-1,-1,-1};
            for(V j=0;j<shortSet.size();++j)if(!seen[j]){
                auto& w=shortSet[j];V countAdd=missing(w,part);
                V shared=w.size()-countAdd,sum=0;
                for(V h:w)sum+=count[h];
                bool paired=(mode&2)!=0;
                array<int,4> score=paired?
                    array<int,4>{int(shared),int(w.size()),int(sum),-int(j)}:
                    array<int,4>{int(shared),int(w.size()),-int(j),int(sum)};
                if(y==UINT32_MAX||score>reward){
                    y=j;take=countAdd;best=part;reward=score;
                }
            }
            if(y>=seen.size()||!take)throw logic_error("stale window coverage");
            for(V i=1;i<take;++i)for(V j=i;j&&count[best[j]]<count[best[j-1]];--j)swap(best[j],best[j-1]);
            for(V i=0;i<take;++i)commit(best[i]);
            if(!seen[y])throw logic_error("append failed to satisfy selected window");
        }
        if(mode&1)reverse(row.begin(),row.end());
        return row;
    }
    explicit Packing(const vector<List>& input,V rounds=2,bool prove=true){
        List alphabet;
        for(auto& w:input)alphabet.insert(alphabet.end(),w.begin(),w.end());
        sort(alphabet.begin(),alphabet.end());alphabet.erase(std::unique(alphabet.begin(),alphabet.end()),alphabet.end());
        unique=alphabet.size();
        vector<List> requests,required,small;
        set<List> seen;
        vector<uint8_t> present(unique);
        for(auto& r:input){
            List w;
            for(V x:r)w.push_back(lower_bound(alphabet.begin(),alphabet.end(),x)-alphabet.begin());
            requests.push_back(w);
            if(!seen.insert(w).second)continue;
            if(w.size()<=4)small.push_back(w);
            else{required.push_back(w);for(V x:w)present[x]=1;}
        }
        tape=monotone::Packing(requests).tape;fixed=tape.size();
        auto longOnly=monotone::Packing(required).tape;
        mandatory=longOnly.size()+count(present.begin(),present.end(),0);
        adjacency=prove?degree(requests,unique):unique;
        bound=max(mandatory,adjacency);
        for(V r=0;r<rounds&&tape.size()>bound;++r){
            auto alt=grow(longOnly,small,unique,r);
            if(alt.size()<tape.size()){tape.swap(alt);selected=r+1;}
        }
        if(tape.size()<bound||bound<unique||tape.size()>fixed)throw logic_error("invalid row bounds");
        place.resize(input.size());
        for(V i=0;i<input.size();++i)if(!locate(tape,requests[i],place[i]))throw logic_error("missing physical filter");
        for(V& x:tape)x=alphabet[x];
    }
};
} // lab::window_pack
