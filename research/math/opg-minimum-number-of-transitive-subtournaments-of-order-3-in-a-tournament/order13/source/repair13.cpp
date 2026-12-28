// Exact local repacking of at most three prior arc-disjoint Latin triples.
#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <functional>
using namespace std;using U=uint64_t;using W=unsigned __int128;
struct Tri{W edges,cyc1,cyc2;array<int,3>v;};static vector<Tri>tri;static int eid[13][13],tid[13][13][13];static vector<int>local[3];
extern "C" void init_repair(){
 if(!tri.empty())return;int e=0;
 for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)eid[i][j]=eid[j][i]=e++;
 for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)for(int k=j+1;k<13;k++){
  W a=W(1)<<eid[i][j],b=W(1)<<eid[i][k],c=W(1)<<eid[j][k];
  int q=tri.size();tid[i][j][k]=q;tri.push_back({a|b|c,a|c,b,{i,j,k}});
  if(i/4==j/4&&(k==12||i/4==k/4))local[i/4].push_back(q);
 }
}
struct Pack{W m;int i,j;};
extern "C" int find_repair(U lo,U hi,int type,int maxremove,int* out,int lim,U seed){
 W val=W(lo)|(W(hi)<<64);bool good[286];for(int i=0;i<286;i++){auto&t=tri[i];W v=val&t.edges;good[i]=v!=t.cyc1&&v!=t.cyc2;}
 vector<int>known;W all=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++){int q=tid[i][4+j][8+(type?(i+j)%4:(i^j))];if(i||j){if(!good[q])return -1;known.push_back(q);all|=tri[q].edges;}}
 if(good[tid[0][4][8]])return -1;
 W base=((W(1)<<78)-1)^all;
 vector<Pack>packs[3];for(int g=0;g<3;g++){
  for(int i:local[g])if(good[i])for(int j:local[g])if(i<j&&good[j]&&!(tri[i].edges&tri[j].edges))packs[g].push_back({tri[i].edges|tri[j].edges,i,j});
  for(int i:local[g])if(good[i])packs[g].push_back({tri[i].edges,i,-1});packs[g].push_back({0,-1,-1});
 }
 int found=0;vector<int>removed,selected;bool retained[286]={};
 for(int i:known)retained[i]=true;
 auto solve=[&](W avail,int k){
  vector<int>cross;
  for(int i=0;i<286;i++)if(good[i]&&!(tri[i].edges&~avail)){
   auto v=tri[i].v;if(v[0]/4!=v[1]/4||(v[2]!=12&&v[0]/4!=v[2]/4))cross.push_back(i);
  }
  // Prefer triangles through x and with one cross edge.
  stable_sort(cross.begin(),cross.end(),[](int a,int b){return tri[a].v[2]==12&&tri[b].v[2]!=12;});
  auto record=[&](array<Pack,3> p){int q=0;for(int i:known)if(retained[i])out[22*found+q++]=i;for(int i:selected)out[22*found+q++]=i;for(auto t:p){if(t.i>=0&&q<22)out[22*found+q++]=t.i;if(t.j>=0&&q<22)out[22*found+q++]=t.j;if(q==22)break;}if(q==22){found++;return true;}return false;};
  function<bool(int,W)>dfs=[&](int start,W used){
   array<Pack,3>p;int sum=selected.size();
   for(int g=0;g<3;g++){for(auto t:packs[g])if(!(t.m&used)){p[g]=t;sum+=(t.i>=0)+(t.j>=0);break;}}
   if(sum>=k)return record(p);
   if((int)selected.size()+(int)cross.size()-start+6<k)return false;
   for(int j=start;j<(int)cross.size();j++){int q=cross[j];W em=tri[q].edges;if(used&em)continue;selected.push_back(q);if(dfs(j+1,used|em)){selected.pop_back();return true;}selected.pop_back();}
   return false;
  };
  dfs(0,0);return found==lim;
 };
 // Enumerate small deletion subsets; all sets are legitimate constructive witnesses.
 // Fixed cyclic transversal not part of known.
 int off=seed%15;rotate(known.begin(),known.begin()+off,known.end());
 for(int r=0;r<=maxremove;r++){
  function<bool(int,int,W)>rec=[&](int start,int n,W avail){if(!n)return solve(avail,7+r);for(int i=start;i<=15-n;i++){int q=known[i];retained[q]=false;if(rec(i+1,n-1,avail|tri[q].edges)){retained[q]=true;return true;}retained[q]=true;}return false;};
  if(rec(0,r,base))return found;
 }
 return found;
}
