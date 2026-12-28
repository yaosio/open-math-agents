// Exploratory K8 capacity profiles for four shared vertices; no global proof.
#include <array>
#include <vector>
#include <cstdint>
#include <functional>
#include <algorithm>
using namespace std;using U=uint64_t;
struct Tri{unsigned em,c1,c2;};static vector<Tri>tri;static int eid[8][8];struct Pack{U ts;uint8_t n,s;};static vector<Pack>packs;
extern "C" int init_local8(){if(!tri.empty())return packs.size();int e=0;for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)eid[i][j]=eid[j][i]=e++;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int k=j+1;k<8;k++){unsigned a=1u<<eid[i][j],b=1u<<eid[i][k],c=1u<<eid[j][k];tri.push_back({a|b|c,a|c,b});}
 function<void(int,unsigned,U,int)>rec=[&](int start,unsigned used,U ts,int n){packs.push_back({ts,(uint8_t)n,(uint8_t)(used>>22)});for(int j=start;j<56;j++)if(!(tri[j].em&used))rec(j+1,used|tri[j].em,ts|(1ull<<j),n+1);};rec(0,0,0,0);sort(packs.begin(),packs.end(),[](auto&a,auto&b){return a.n>b.n;});return packs.size();}
extern "C" void profile8(unsigned m,uint8_t*out){U good=0;for(int i=0;i<56;i++){unsigned x=m&tri[i].em;if(x!=tri[i].c1&&x!=tri[i].c2)good|=1ull<<i;}for(int i=0;i<64;i++)out[i]=0;
 for(auto p:packs){if((p.ts&good)!=p.ts)continue;for(int j=0;j<64;j++)if((j&p.s)==p.s&&out[j]<p.n)out[j]=p.n;if(out[0]&&p.n<=out[0])break;}}
