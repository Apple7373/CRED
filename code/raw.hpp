#pragma once
#include <bits/stdc++.h>
#include <sys/stat.h>
#include <sys/resource.h>
#include <sys/mman.h>
#include <fcntl.h>
#include <unistd.h>
namespace run14 {
using namespace std;
using U=uint32_t;using I=int32_t;using Z=uint64_t;using Ids=vector<U>;using Ops=vector<I>;using Hit=pair<U,U>;
static_assert(sizeof(int)==4&&sizeof(Hit)==8);
inline void ensure(bool yes,const string &s){if(!yes)throw runtime_error(s);}
inline Z tick(){return chrono::duration_cast<chrono::nanoseconds>(chrono::steady_clock::now().time_since_epoch()).count();}
inline Z peak(){rusage u{};getrusage(RUSAGE_SELF,&u);return u.ru_maxrss;}
inline Z rss(){ifstream f("/proc/self/statm");Z x,y;f>>x>>y;return y*(sysconf(_SC_PAGESIZE)/1024);}
struct CSR{
 struct Arc{U v,w;};
 const U *base,*off;const Arc* edges;U n,m;size_t len;
 explicit CSR(string g){
  string name="data/"+g+".csr";len=filesystem::file_size(name);int fd=open(name.c_str(),O_RDONLY);
  ensure(fd!=-1,name);
  base=(const U*)mmap(0,len,PROT_READ,MAP_SHARED,fd,0);close(fd);ensure(base!=MAP_FAILED,"map");
  n=base[0];m=base[1];off=base+2;edges=(const Arc*)(off+n+2);
  ensure(len==4ULL*(4+n+2ULL*m)&&off[n+1]==m,"CSR size");
 }
 ~CSR(){munmap((void*)base,len);}
};
template<class T>inline vector<T> readfile(const string&path){
 ifstream f(path,ios::binary|ios::ate);ensure(f.good(),"input "+path);auto bytes=f.tellg();ensure(bytes>0&&bytes%sizeof(T)==0,"bad size "+path);
 vector<T> a(size_t(bytes)/sizeof(T));f.seekg(0);f.read((char*)a.data(),bytes);ensure(f.good(),"short "+path);return a;
}
template<class T>inline void savefile(string path,const vector<T>&v){
 ofstream f(path+".tmp",ios::binary);f.write((const char*)v.data(),sizeof(T)*v.size());f.close();ensure(f.good(),"write failed "+path);filesystem::rename(path+".tmp",path);
}
inline string folder(string g,int s,int d=0){return "data/"+g+"/"+to_string(s)+"/"+(d?to_string(d)+"/":"");}
inline string results(string g,int s,int d){return "gold/"+g+"/"+to_string(s)+"/"+to_string(d)+"/";}
inline U seedOf(int i){static U seeds[]={208351351,648847665,881772167,365453041,675821069,219798870};ensure(i>=0&&i<6,"seed index");return seeds[i];}
inline Z mix(Z a,U b){return (a^b)*1099511628211ULL;}
inline string stats_path(string out){auto p=out.find_last_of('/');if(p!=string::npos)filesystem::create_directories(out.substr(0,p));return out;}
}
