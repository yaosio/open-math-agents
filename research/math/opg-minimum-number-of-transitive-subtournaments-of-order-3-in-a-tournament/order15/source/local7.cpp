// Local K7 capacity profile indexed by allowed shared edges of vertices4,5,6.
#include <array>
#include <vector>
#include <cstdint>
#include <functional>
#include <algorithm>
using namespace std;using U=uint64_t;
struct Tri{unsigned em,c1,c2;};static vector<Tri>tri;static int eid[7][7];struct Pack{U ts;uint8_t n,s;};static vector<Pack>packs;
extern "C" int init_local7(){if(!tri.empty())return packs.size();int e=0;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)eid[i][j]=eid[j][i]=e++;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++){unsigned a=1u<<eid[i][j],b=1u<<eid[i][k],c=1u<<eid[j][k];tri.push_back({a|b|c,a|c,b});}
 unsigned sb[3]={1u<<eid[4][5],1u<<eid[4][6],1u<<eid[5][6]};
 function<void(int,unsigned,U,int)>rec=[&](int start,unsigned used,U ts,int n){int s=0;for(int i=0;i<3;i++)if(used&sb[i])s|=1<<i;packs.push_back({ts,(uint8_t)n,(uint8_t)s});for(int j=start;j<35;j++)if(!(tri[j].em&used))rec(j+1,used|tri[j].em,ts|(1ull<<j),n+1);};rec(0,0,0,0);sort(packs.begin(),packs.end(),[](auto&a,auto&b){return a.n>b.n;});return packs.size();}
extern "C" void profile(unsigned m,uint8_t*out){U good=0;for(int i=0;i<35;i++){unsigned x=m&tri[i].em;if(x!=tri[i].c1&&x!=tri[i].c2)good|=1ull<<i;}for(int i=0;i<8;i++)out[i]=0;
 for(auto p:packs){if((p.ts&good)!=p.ts)continue;for(int j=0;j<8;j++)if((j&p.s)==p.s&&out[j]<p.n)out[j]=p.n;if(out[0]&&p.n<=out[0])break;}
}
