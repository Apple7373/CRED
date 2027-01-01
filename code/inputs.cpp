#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;using I=int32_t;using U64=uint64_t;using V=vector<I>;
template<class T> void must(T&& c){if(!c)throw runtime_error("invalid input or output");}
void write_vec(const string& dest,const V& a){
 ofstream f(dest+".tmp",ios::binary);f.write((char*)a.data(),a.size()*4);f.close();must(f.good());filesystem::rename(dest+".tmp",dest);
}
V sample_unique(int n,int k,U64 seed){
 V v;v.reserve(k);mt19937_64 r(seed);vector<unsigned char>b(n+1);
 while((int)v.size()<k){int x=1+r()%n;if(!b[x]){b[x]=1;v.push_back(x);}}
 return v;
}
struct Pool{
 int n;V list,idx;mt19937_64 r;
 Pool(int N,const V& o,U64 seed):n(N),list(o),idx(n+1,-1),r(seed){int i=0;for(auto v:o){must(1<=v&&v<=n&&idx[v]<0);idx[v]=i++;}}
 int any(){return list[r()%list.size()];}
 int fresh(){while(1){int v=1+r()%n;if(idx[v]<0)return v;}}
 void add(int x){if(x>0){must(idx[x]<0);idx[x]=list.size();list.push_back(x);}
  else{x=-x;must(idx[x]>=0);auto last=list.back();list[idx[x]]=last;idx[last]=idx[x];idx[x]=-1;list.pop_back();}}
};
int main(int argc,char**argv){
 string g=argv[1];int n=stoi(argv[2]),si=stoi(argv[3]);U64 seed=stoull(argv[4]);
 string root="data/"+g+"/"+to_string(si)+"/";filesystem::create_directories(root);
 map<string,U64> seeds;string key;U64 value;while(cin>>key>>value)seeds[key]=value;
 V query=sample_unique(n,11000,seed*971+37),full=sample_unique(n,n/10,seed+313);
 write_vec(root+"q.bin",query);
 for(int den:{1000,10000,100,10}){
  string path=root+to_string(den)+"/";filesystem::create_directories(path);
  int m=n/den;V obj(full.begin(),full.begin()+m);write_vec(path+"obj.bin",obj);
  for(string op:{"pair","ins","del","half","mix","big","warm"}){
   if(den!=1000&&op!="pair"&&op!="warm")continue;
   if((op=="big"||op=="del")&&g!="USA"&&g!="CTR")continue;
   const string p=op+"-"+to_string(den);
   Pool state(n,obj,seeds.at(p+"-id"));
   mt19937_64 rng(seeds.at(p+"-type"));
   int small=m,large=m,tries=0,added=0,removed=0;
   vector<int> a;
   auto commit=[&](int x){state.add(x);a.push_back(x);added+=x>0;removed+=x<0;small=min(small,int(state.list.size()));large=max(large,int(state.list.size()));};
   if(op=="pair"||op=="big"||op=="warm"){
    int pairs=op=="pair"?10000:op=="warm"?500:1000;
    vector<int> tags(pairs);fill(tags.begin(),tags.begin()+pairs/2,1);shuffle(tags.begin(),tags.end(),rng);
    for(int t:tags){int u=state.any(),v=state.fresh();if(t){commit(v);commit(-u);}else{commit(-u);commit(v);}must(int(state.list.size())==m);}
   }else if(op=="ins"){for(int i=0;i<10000;i++)commit(state.fresh());}
   else if(op=="del"||op=="half"){int lim=op=="del"?10000:m/2;for(int i=0;i<lim;i++)commit(-state.any());}
   else if(op=="mix"){
    V tags(10000,-1);fill(tags.begin(),tags.begin()+5000,1);
    do{
      ++tries;shuffle(tags.begin(),tags.end(),rng);int t=m;bool ok=true;
      for(int x:tags){t+=x; if(t<20||t>n){ok=false;break;}}
      if(ok)break;
    }while(tries<100000);
    for(int t:tags)commit(t>0?state.fresh():-state.any());
   }
   must(small>=20&&large<=n&&added+removed==int(a.size())&&m+added-removed==int(state.list.size()));
   write_vec(path+op+".bin",a);
   if(op!="warm"){
     V ask=sample_unique(n,a.size(),seeds.at(p+"-check"));write_vec(path+op+".q",ask);
   }
   cout<<g<<','<<si<<','<<seed<<','<<den<<','<<op<<','<<m<<','<<added<<','<<removed<<','<<state.list.size()<<','<<small<<','<<large<<','<<tries<<'\n';
  }
 }
}
