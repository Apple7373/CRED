#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
struct Arc{U v,w;};
void test(bool ok){if(!ok)throw runtime_error("input or output failure");}
int main(int argc,char**argv){
 string g=argv[1],path="graphs/USA-road-d."+g+".gr",dest="data/"+g;
 FILE* f=fopen(path.c_str(),"r");test(f!=nullptr);
 FILE* b=fopen(("../../ten-index/datasets/USA-road-d."+g+".gr").c_str(),"r");
 vector<vector<Arc>> adj;
 U n=0,m=0,ac=0,loops=0,unique=0,smaller=0,maxw=0;
 char buf[1024];
 bool same=true;
 auto put=[&](U a,U y,U w){
  for(auto &e:adj[a])if(e.v==y){if(w<e.w){smaller++;e.w=w;}return;}
  adj[a].push_back({y,w});++unique;
 };
 while(fgets(buf,sizeof buf,f)){
  if(buf[0]=='p'){
    test(sscanf(buf,"p sp %u %u",&n,&m)==2);adj.resize(n+1);
    if(b){U x,y;test(fscanf(b,"%u%u",&x,&y)==2&&x==n&&y==m);}
  }else if(buf[0]=='a'){
    U x,y,w;test(sscanf(buf,"a %u%u%u",&x,&y,&w)==3&&x>=1&&x<=n&&y>=1&&y<=n&&w>0&&w<999999999);
    if(b){U a,c,d;test(fscanf(b,"%u%u%u",&a,&c,&d)==3);same&=a==x&&y==c&&w==d;}
    ac++;maxw=max(w,maxw);if(x==y){loops++;continue;}
    put(x,y,w);put(y,x,w);
  }
 }
 test(n&&m==ac&&unique%2==0);fclose(f);
 if(b){U x;test(fscanf(b,"%u",&x)!=1);fclose(b);}
 vector<U> off(n+2);
 FILE* o=fopen((dest+".edges.tmp").c_str(),"w");test(o);
 fprintf(o,"%u %u\n",n,unique/2);
 for(U i=1;i<=n;++i){
   off[i+1]=off[i]+adj[i].size();
   for(auto a:adj[i])if(i<a.v)fprintf(o,"%u %u %u\n",i,a.v,a.w);
 }
 test(!ferror(o)&&!fclose(o));
 test(rename((dest+".edges.tmp").c_str(),(dest+".edges").c_str())==0);
 o=fopen((dest+".csr.tmp").c_str(),"wb");test(o);fwrite(&n,4,1,o);fwrite(&unique,4,1,o);fwrite(off.data(),4,n+2,o);
 for(U i=1;i<=n;++i)fwrite(adj[i].data(),sizeof(Arc),adj[i].size(),o);
 test(!ferror(o)&&!fclose(o));
 test(rename((dest+".csr.tmp").c_str(),(dest+".csr").c_str())==0);
 cout<<g<<' '<<n<<' '<<ac<<' '<<unique<<' '<<loops<<' '<<smaller<<' '<<maxw<<" TEN="<<(b?(same?"same":"different"):"use_edges")<<endl;
}
