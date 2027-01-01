#include "raw.hpp"
using namespace run14;
int main(int argc,char**argv)try{
 string gold=argv[1],ans=argv[2];int k=stoi(argv[3]);
 auto truth=readfile<U>(gold);auto ids=readfile<U>(ans);
 bool query=string(argv[4])=="q";
 auto src=readfile<U>(argv[5]);Ops edits;if(!query)edits=readfile<I>(argv[6]);
 size_t count=query?src.size()-1000:2*edits.size();ensure(ids.size()==count*k,"answer length");
 size_t at=0,bad=0,validtie=0;Ids seen(k);int first=-1;Z h=0;
 for(size_t j=0;j<count;j++){
  ensure(at+2<=truth.size(),"short ref");U q=truth[at++],m=truth[at++];ensure(m>=U(k)&&at+2*m<=truth.size(),"ref row");
  ensure(q==(query?src[j+1000]:j%2?U(abs(edits[j/2])):src[j/2]),"query order");
  bool ok=true,tie=false;
  for(int z=0;z<k;z++){
   U got=ids[j*k+z];h=mix(h,got);seen[z]=got;
   if(got==truth[at+2*z])continue;
   tie=true;U dist=truth[at+2*z+1];bool match=false;
   for(U r=0;r<m;++r){if(truth[at+2*r+1]>dist)break;if(truth[at+2*r]==got&&truth[at+2*r+1]==dist){match=true;break;}}
   if(!match){ok=false;if(first<0){first=j;cerr<<"first_bad row="<<j<<" q="<<q<<" pos="<<z<<" got="<<got<<" expected="<<truth[at+2*z]<<" dist="<<dist<<'\n';}}
  }
  if(tie){sort(seen.begin(),seen.end());ok&=adjacent_find(seen.begin(),seen.end())==seen.end();}
  if(!ok)bad++;else validtie+=tie;
  at+=2*m;
 }
 ensure(at==truth.size(),"ref extra");cout<<count<<','<<k<<','<<bad<<','<<validtie<<','<<h<<endl;
 return bad?3:0;
}catch(exception&e){cerr<<e.what()<<endl;return 2;}
