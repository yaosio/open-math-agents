#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <numeric>
#include <vector>
#include <random>
#include <cstdio>
using namespace std;
using U=uint64_t;
struct Tri{int a,b,c;U edges,cyc1,cyc2;};
struct Template{array<U,3> mask{};array<uint8_t,15> ts{};double quality=0;};
static int edgeid[11][11],tid[11][11][11];static vector<Tri> tri;static vector<Template> templates;static vector<int> order;
static vector<array<int,6>> matches;
static vector<array<int,5>> factors;
extern "C" int init_templates(){
 if(!templates.empty())return templates.size();int m=0;for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)edgeid[i][j]=edgeid[j][i]=m++;
 for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)for(int k=j+1;k<11;k++){U a=1ull<<edgeid[i][j],b=1ull<<edgeid[i][k],c=1ull<<edgeid[j][k];tid[i][j][k]=tri.size();tri.push_back({i,j,k,a|b|c,a|c,b});}
 int e[6][6],id=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)e[i][j]=e[j][i]=id++;
 vector<int> mm;array<int,6> ar{};function<void(int,int)> rec=[&](int used,int pos){if(used==63){matches.push_back(ar);int z=0;for(int k=0;k<6;k+=2)z|=1<<e[ar[k]][ar[k+1]];mm.push_back(z);return;}int u=__builtin_ctz((~used)&63);for(int v=u+1;v<6;v++)if(!(used>>v&1)){ar[pos]=u;ar[pos+1]=v;rec(used|(1<<u)|(1<<v),pos+2);}};rec(0,0);
 array<int,5> f{};function<void(int,int,int)> fact=[&](int start,int used,int pos){if(pos==5){if(used==32767)factors.push_back(f);return;}for(int j=start;j<(int)matches.size();j++)if(!(used&mm[j])){f[pos]=j;fact(j+1,used|mm[j],pos+1);}};fact(0,0,0);
 for(int s=0;s<(1<<11);s++)if(__builtin_popcount(s)==5){vector<int>a,b;for(int i=0;i<11;i++)(s>>i&1?a:b).push_back(i);for(auto ff:factors){array<int,5> p{0,1,2,3,4};do{Template t;int k=0;for(int j=0;j<5;j++){auto mat=matches[ff[j]];for(int v=0;v<6;v+=2){array<int,3>x{a[p[j]],b[mat[v]],b[mat[v+1]]};sort(x.begin(),x.end());int q=tid[x[0]][x[1]][x[2]];t.ts[k++]=q;t.mask[q/64]|=1ull<<(q%64);}}templates.push_back(t);}while(next_permutation(p.begin(),p.end()));}}
 order.resize(templates.size());iota(order.begin(),order.end(),0);return templates.size();
}
extern "C" void get_template(int id,int*out){auto&t=templates.at(id);for(int i=0;i<15;i++)out[i]=t.ts[i];}
extern "C" void prepare(U fixed,U val){
 vector<double> pb;for(auto t:tri){int free=__builtin_popcountll(t.edges&~fixed);double p=((val&fixed&t.edges)==(t.cyc1&fixed)?1:0)+((val&fixed&t.edges)==(t.cyc2&fixed)?1:0);pb.push_back(p/(1<<free));}
 for(auto &t:templates){double a=1,b=0,c=0;for(int j:t.ts){double p=pb[j];c=c*(1-p)+b*p;b=b*(1-p)+a*p;a*=1-p;}t.quality=a+b+c;}
 sort(order.begin(),order.end(),[](int i,int j){if(templates[i].quality!=templates[j].quality)return templates[i].quality>templates[j].quality;return i<j;});
}
extern "C" int find_templates(U val,int*out,int limit,const uint8_t*used){
 array<U,3> cyc{};for(int i=0;i<(int)tri.size();i++){auto t=tri[i];U v=val&t.edges;if(v==t.cyc1||v==t.cyc2)cyc[i/64]|=1ull<<(i%64);}int nr=0;for(int j:order){if(used&&used[j])continue;auto &t=templates[j];int b=__builtin_popcountll(cyc[0]&t.mask[0])+__builtin_popcountll(cyc[1]&t.mask[1])+__builtin_popcountll(cyc[2]&t.mask[2]);if(b<=2){out[nr++]=j;if(nr==limit)break;}}return nr;
}
extern "C" int get_factor_count(){return factors.size();}
