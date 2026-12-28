#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <functional>
#include <unordered_map>
using namespace std;using U=uint64_t;using W=unsigned __int128;
struct Tri{W edges,cyc1,cyc2;array<int,3>v;};static vector<Tri>tri;static int eid[16][16],tid[16][16][16];static vector<int>local[3];static W xy[6],gmask[3],crossmask;static vector<array<int,3>> alloc;
struct Pack{W m;U bits;array<int,8>ids;int n,shared;};static vector<Pack>allpacks[3];
extern "C" void init_repair(){
 if(!tri.empty())return;int e=0;
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)eid[i][j]=eid[j][i]=e++;int ee=0;for(int i=12;i<16;i++)for(int j=i+1;j<16;j++)xy[ee++]=W(1)<<eid[i][j];for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(!(a&b))alloc.push_back({a,b,63^(a|b)});
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)for(int k=j+1;k<16;k++){
  W a=W(1)<<eid[i][j],b=W(1)<<eid[i][k],c=W(1)<<eid[j][k];
  int q=tri.size();tid[i][j][k]=q;tri.push_back({a|b|c,a|c,b,{i,j,k}});
  if(i>=12){for(int g=0;g<3;g++)local[g].push_back(q);}else if((j>=12||i/4==j/4)&&(k>=12||i/4==k/4))local[i/4].push_back(q);
 }
 for(int g=0;g<3;g++)for(int i=0;i<16;i++)for(int j=i+1;j<16;j++)if((i>=12||i/4==g)&&(j>=12||j/4==g))gmask[g]|=W(1)<<eid[i][j];
 crossmask=((W(1)<<120)-1)&~(gmask[0]|gmask[1]|gmask[2]);
 for(int g=0;g<3;g++){Pack p{0,0,{},0,0};function<void(int)> rec=[&](int start){p.shared=0;for(int i=0;i<6;i++)if(p.m&xy[i])p.shared|=1<<i;allpacks[g].push_back(p);if(p.n==8)return;for(int j=start;j<(int)local[g].size();j++){int q=local[g][j];W em=tri[q].edges;if(p.m&em)continue;p.ids[p.n++]=q;p.m|=em;p.bits|=U(1)<<j;rec(j+1);p.m^=em;p.bits^=U(1)<<j;p.n--;}};rec(0);sort(allpacks[g].begin(),allpacks[g].end(),[](auto&a,auto&b){return a.n>b.n;});}
}
extern "C" int find_robust(U lo,U hi,int type,int* out,U seed){
 int ncyc=0,lim=6;W val=W(lo)|(W(hi)<<64);bool good[560];for(int i=0;i<560;i++){auto&t=tri[i];W v=val&t.edges;good[i]=v!=t.cyc1&&v!=t.cyc2;}
 vector<int>known;W all=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++){int q=tid[i][4+j][8+(type?(i+j)%4:(i^j))];if(!ncyc||i||j){if(!good[q])return -1;known.push_back(q);all|=tri[q].edges;}}
 if(ncyc&&good[tid[0][4][8]])return -1;
 int nk=known.size();W base=((W(1)<<120)-1)^all;
 vector<Pack>packs[3];for(int g=0;g<3;g++){U bits=0;for(int j=0;j<(int)local[g].size();j++)if(good[local[g][j]])bits|=U(1)<<j;for(auto &p:allpacks[g])if((p.bits&bits)==p.bits)packs[g].push_back(p);}
 struct Hash{size_t operator()(W x)const{return uint64_t(x)^(uint64_t(x>>64)*0x9e3779b97f4a7c15ull);}};
 unordered_map<W,array<Pack*,64>,Hash> cache[3];
 auto bestof=[&](int g,W used)->const array<Pack*,64>&{
  used &= gmask[g];auto it=cache[g].find(used);if(it!=cache[g].end())return it->second;
  array<Pack*,64> best{};
  for(auto &t:packs[g])if(!(t.m&used)){
   for(int z=t.shared;;z=(z+1)|t.shared){if(!best[z])best[z]=&t;if(z==63)break;}
   if(best[0])break;
  }
  return cache[g].emplace(used,best).first->second;
 };
 int found=0;vector<int>selected;bool retained[560]={};for(int i:known)retained[i]=true;
 auto solve=[&](W avail,int k){
  vector<int>cross;
  for(int i=0;i<560;i++)if(good[i]&&!(tri[i].edges&~avail)){
   auto v=tri[i].v;if((v[1]<12&&v[0]/4!=v[1]/4)||(v[2]<12&&v[0]/4!=v[2]/4))cross.push_back(i);
  }
  stable_sort(cross.begin(),cross.end(),[](int a,int b){return tri[a].v[2]>=12&&tri[b].v[2]<12;});
  auto record=[&](array<Pack,3> p){int q=0;for(int i:known)if(retained[i])out[35*found+q++]=i;for(int i:selected)if(q<35)out[35*found+q++]=i;for(auto t:p)for(int j=0;j<t.n&&q<35;j++)out[35*found+q++]=t.ids[j];if(q==35){found++;return true;}return false;};
  function<bool(int,W)>dfs=[&](int start,W used){
   array<Pack,3>p;const auto&b0=bestof(0,used);const auto&b1=bestof(1,used);const auto&b2=bestof(2,used);int sum=-1;
   for(auto a:alloc){int z=selected.size()+b0[a[0]]->n+b1[a[1]]->n+b2[a[2]]->n;if(z>sum){sum=z;p={*b0[a[0]],*b1[a[1]],*b2[a[2]]};}}
   if(sum>=k)return record(p);
   W rem=avail&crossmask&~used;int r=__builtin_popcountll(U(rem))+__builtin_popcountll(U(rem>>64));
   if(sum+min(r,(int)cross.size()-start)<k)return false;
   for(int j=start;j<(int)cross.size();j++){int q=cross[j];W em=tri[q].edges;if(used&em)continue;selected.push_back(q);if(dfs(j+1,used|em)){selected.pop_back();return true;}selected.pop_back();}
   return false;
  };
  dfs(0,0);return found==lim;
 };
 int off=seed%nk;rotate(known.begin(),known.begin()+off,known.end());
 for(int q:known){
  found=0;retained[q]=false;
  auto v=tri[q].v;W a=W(1)<<eid[v[0]][v[1]],b=W(1)<<eid[v[0]][v[2]],c=W(1)<<eid[v[1]][v[2]];
  bool allgood=true;
  for(int o=0;o<8;o++)if(o!=2&&o!=5){
   W m=(val&~tri[q].edges)|((o&1)?a:0)|((o&2)?b:0)|((o&4)?c:0);
   for(int i=0;i<560;i++)if(tri[i].edges&tri[q].edges){auto&t=tri[i];W z=m&t.edges;good[i]=z!=t.cyc1&&z!=t.cyc2;}
   int prev=found;solve(base|tri[q].edges,35-nk+1);
   if(found==prev){allgood=false;break;}
  }
  retained[q]=true;
  for(int i=0;i<560;i++)if(tri[i].edges&tri[q].edges){auto&t=tri[i];W z=val&t.edges;good[i]=z!=t.cyc1&&z!=t.cyc2;}
  if(allgood){out[210]=q;return 1;}
 }
 return 0;
}
