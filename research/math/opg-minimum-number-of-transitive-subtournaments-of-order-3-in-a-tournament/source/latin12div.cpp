#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;using W=unsigned __int128;struct Tri{W edges,cyc1,cyc2;};struct Temp{array<uint64_t,4>mask{};array<uint8_t,16>ts{};float quality=0;};static vector<Temp> tm;static vector<Tri> tri;static vector<int>order;static int eid[12][12],tid[12][12][12];
extern "C" int init_latin(){if(!tm.empty())return tm.size();int q=0;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)eid[i][j]=eid[j][i]=q++;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)for(int k=j+1;k<12;k++){W a=W(1)<<eid[i][j],b=W(1)<<eid[i][k],c=W(1)<<eid[j][k];tid[i][j][k]=tri.size();tri.push_back({a|b|c,a|c,b});}
 vector<array<int,16>>ls;array<int,16> a{};int rm[4]={},cm[4]={};function<void(int)> rec=[&](int k){if(k==16){ls.push_back(a);return;}int r=k/4,c=k%4;for(int x=0;x<4;x++)if(!((rm[r]|cm[c])>>x&1)){rm[r]^=1<<x;cm[c]^=1<<x;a[k]=x;rec(k+1);rm[r]^=1<<x;cm[c]^=1<<x;}};rec(0);tm.reserve(5775*576);
 for(int a=1;a<4096;a+=2)if(__builtin_popcount(a)==4){int z=4095^a;int low=z&-z;for(int b=z;b;b=(b-1)&z)if((b&low)&&__builtin_popcount(b)==4){int c=z^b;vector<int>A,B,C;for(int i=0;i<12;i++){if(a>>i&1)A.push_back(i);if(b>>i&1)B.push_back(i);if(c>>i&1)C.push_back(i);}for(auto l:ls){Temp t;for(int i=0;i<4;i++)for(int j=0;j<4;j++){array<int,3>v{A[i],B[j],C[l[4*i+j]]};sort(v.begin(),v.end());int h=tid[v[0]][v[1]][v[2]];t.ts[4*i+j]=h;t.mask[h/64]|=1ull<<(h%64);}tm.push_back(t);}}}
 order.resize(tm.size());iota(order.begin(),order.end(),0);return tm.size();}
static int pop(W x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
extern "C" void prepare_latin(U ml,U mh,U vl,U vh){W mask=W(ml)|(W(mh)<<64),val=W(vl)|(W(vh)<<64);vector<float>p;for(auto t:tri){int free=pop(t.edges&~mask);float q=((val&mask&t.edges)==(t.cyc1&mask)?1:0)+((val&mask&t.edges)==(t.cyc2&mask)?1:0);p.push_back(q/(1<<free));}for(auto&t:tm){float a=1,b=0;for(int i:t.ts){b=b*(1-p[i])+a*p[i];a*=1-p[i];}t.quality=a+b;}sort(order.begin(),order.end(),[](int a,int b){if(tm[a].quality!=tm[b].quality)return tm[a].quality>tm[b].quality;return a<b;});}
extern "C" int find_latin(U low,U high,int*out,int lim,const uint8_t*used){W val=W(low)|(W(high)<<64);array<U,4>cyc{};for(int i=0;i<220;i++){auto t=tri[i];W b=val&t.edges;if(b==t.cyc1||b==t.cyc2)cyc[i/64]|=1ull<<(i%64);}int n=0;array<bool,5775>part{};for(int j:order){if((used&&used[j])||part[j/576])continue;auto&t=tm[j];int bad=0;for(int k=0;k<4;k++)bad+=__builtin_popcountll(t.mask[k]&cyc[k]);if(bad<=1){part[j/576]=true;out[n++]=j;if(n==lim)break;}}return n;}
extern "C" void get_latin(int id,int*out){for(int i=0;i<16;i++)out[i]=tm.at(id).ts[i];}
