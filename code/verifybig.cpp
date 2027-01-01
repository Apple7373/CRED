#include "raw.hpp"
using namespace run14;
void fetch(ifstream&f,U *a,size_t n){f.read((char*)a,n*4);ensure(f.good(),"short read");}
int main(int argc,char**argv)try{
 if(argc!=7)throw runtime_error("verifybig gold answers k big probes edits");
 U k=stoul(argv[3]);ensure(k&&k<=20000,"range");
 ifstream gold(argv[1],ios::binary),ans(argv[2],ios::binary);
 auto q=readfile<U>(argv[5]);auto e=readfile<I>(argv[6]);ensure(q.size()==e.size(),"input");
 Ids got(k),buf,sorted;Z bad=0,tied=0,h=0;
 for(U j=0;j<2*q.size();j++){
  U meta[2];fetch(gold,meta,2);
  U src=meta[0],m=meta[1],need=min(k,m);
  ensure(src==(j%2?U(abs(e[j/2])):q[j/2])&&m&&m<100000,"wrong probe");
  buf.resize(2*m);fetch(gold,buf.data(),buf.size());fetch(ans,got.data(),k);
  bool ok=true,diff=false;
  for(U r=0;r<need;){
   U z=r+1;
   while(z<m&&buf[2*z+1]==buf[2*r+1])z++;
   U stop=min(z,need);
   if(z==r+1){if(got[r]!=buf[2*r])ok=false;}
   else{
    sorted.assign(got.begin()+r,got.begin()+stop);sort(sorted.begin(),sorted.end());
    U p=r,prior=0;
    for(U i=r;i<stop;i++){
     if(got[i]!=buf[2*i])diff=true;
     U id=sorted[i-r];if(!id||id==prior)ok=false;prior=id;
     while(p<z&&buf[2*p]<id)++p;
     if(p>=z||buf[2*p]!=id)ok=false;else ++p;
    }
   }
   r=stop;
  }
  for(U x=need;x<k;x++)if(got[x]!=0)ok=false;
  for(U v:got)h=mix(h,v);
  if(!ok){if(!bad)cerr<<"first mismatch row="<<j<<" query="<<src<<endl;bad++;}else tied+=diff;
 }
 ensure(gold.peek()==EOF&&ans.peek()==EOF,"extra row");
 cout<<2*q.size()<<','<<k<<','<<bad<<','<<tied<<','<<h<<endl;
 return bad?3:0;
}catch(exception&e){cerr<<e.what()<<endl;return 2;}
