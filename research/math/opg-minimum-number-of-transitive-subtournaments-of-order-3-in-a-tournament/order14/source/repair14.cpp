#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <functional>
using namespace std;using U=uint64_t;using W=unsigned __int128;
struct Tri{W edges,cyc1,cyc2;array<int,3>v;};static vector<Tri>tri;static int eid[14][14],tid[14][14][14];static vector<int>local[3];static W xy;
struct Pack{W m;array<int,4>ids;int n;};static vector<Pack>allpacks[3];
extern "C" void init_repair(){
 if(!tri.empty())return;int e=0;
 for(int i=0;i<14;i++)for(int j=i+1;j<14;j++)eid[i][j]=eid[j][i]=e++;xy=W(1)<<eid[12][13];
 for(int i=0;i<14;i++)for(int j=i+1;j<14;j++)for(int k=j+1;k<14;k++){
  W a=W(1)<<eid[i][j],b=W(1)<<eid[i][k],c=W(1)<<eid[j][k];
  int q=tri.size();tid[i][j][k]=q;tri.push_back({a|b|c,a|c,b,{i,j,k}});
  if((j>=12||i/4==j/4)&&(k>=12||i/4==k/4))local[i/4].push_back(q);
 }
 for(int g=0;g<3;g++){Pack p{0,{},0};function<void(int)> rec=[&](int start){allpacks[g].push_back(p);if(p.n==4)return;for(int j=start;j<(int)local[g].size();j++){int q=local[g][j];W em=tri[q].edges;if(p.m&em)continue;p.ids[p.n++]=q;p.m|=em;rec(j+1);p.m^=em;p.n--;}};rec(0);sort(allpacks[g].begin(),allpacks[g].end(),[](auto&a,auto&b){return a.n>b.n;});}
}
extern "C" int find_repair(U lo,U hi,int type,int ncyc,int maxremove,int* out,int lim,U seed){
 W val=W(lo)|(W(hi)<<64);bool good[364];for(int i=0;i<364;i++){auto&t=tri[i];W v=val&t.edges;good[i]=v!=t.cyc1&&v!=t.cyc2;}
 vector<int>known;W all=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++){int q=tid[i][4+j][8+(type?(i+j)%4:(i^j))];if(!ncyc||i||j){if(!good[q])return -1;known.push_back(q);all|=tri[q].edges;}}
 if(ncyc&&good[tid[0][4][8]])return -1;
 int nk=known.size();W base=((W(1)<<91)-1)^all;
 vector<Pack>packs[3];for(int g=0;g<3;g++)for(auto p:allpacks[g]){bool ok=true;for(int j=0;j<p.n;j++)if(!good[p.ids[j]]){ok=false;break;}if(ok)packs[g].push_back(p);}
 int found=0;vector<int>selected;bool retained[364]={};for(int i:known)retained[i]=true;
 auto solve=[&](W avail,int k){
  vector<int>cross;
  for(int i=0;i<364;i++)if(good[i]&&!(tri[i].edges&~avail)){
   auto v=tri[i].v;if((v[1]<12&&v[0]/4!=v[1]/4)||(v[2]<12&&v[0]/4!=v[2]/4))cross.push_back(i);
  }
  stable_sort(cross.begin(),cross.end(),[](int a,int b){return tri[a].v[2]>=12&&tri[b].v[2]<12;});
  auto record=[&](array<Pack,3> p){int q=0;for(int i:known)if(retained[i])out[26*found+q++]=i;for(int i:selected)if(q<26)out[26*found+q++]=i;for(auto t:p)for(int j=0;j<t.n&&q<26;j++)out[26*found+q++]=t.ids[j];if(q==26){found++;return true;}return false;};
  function<bool(int,W)>dfs=[&](int start,W used){
   array<Pack,3>p,q;int sum=selected.size(),best=0,bg=-1;
   for(int g=0;g<3;g++){
    bool hasa=false,hasb=false;
    for(auto t:packs[g])if(!(t.m&used)){
     if(!hasa){q[g]=t;hasa=true;}
     if(!(t.m&xy)){p[g]=t;hasb=true;break;}
    }
    if(!hasb)return false;
    sum+=p[g].n;int inc=q[g].n-p[g].n;if(inc>best){best=inc;bg=g;}
   }
   if(bg>=0){p[bg]=q[bg];sum+=best;}
   if(sum>=k)return record(p);
   if((int)selected.size()+(int)cross.size()-start+12<k)return false;
   for(int j=start;j<(int)cross.size();j++){int q=cross[j];W em=tri[q].edges;if(used&em)continue;selected.push_back(q);if(dfs(j+1,used|em)){selected.pop_back();return true;}selected.pop_back();}
   return false;
  };
  dfs(0,0);return found==lim;
 };
 int off=seed%nk;rotate(known.begin(),known.begin()+off,known.end());
 for(int r=0;r<=maxremove;r++){
  function<bool(int,int,W)>rec=[&](int start,int n,W avail){if(!n)return solve(avail,26-nk+r);for(int i=start;i<=nk-n;i++){int q=known[i];retained[q]=false;if(rec(i+1,n-1,avail|tri[q].edges)){retained[q]=true;return true;}retained[q]=true;}return false;};
  if(rec(0,r,base))return found;
 }
 return found;
}
