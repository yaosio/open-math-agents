// Exact 4+8 construction oracle: four disjoint perfect matchings, one remaining TT3.
#include <array>
#include <vector>
#include <algorithm>
#include <functional>
#include <cstdint>
#include <random>
using namespace std;using U=uint64_t;using W=unsigned __int128;
struct Tri{W edges,cyc1,cyc2;};static int ids[12][12],tid[12][12][12];static vector<Tri> tri;
struct Match{int em;array<pair<int,int>,4>p;};static vector<Match> matches;
struct Part{array<int,4>s;array<int,8>b;};static vector<Part>parts;static int be[8][8];static vector<array<int,3>>bt;static vector<int>btm;
extern "C" void init_matching(){if(!matches.empty())return;int e=0;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)ids[i][j]=ids[j][i]=e++;for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)for(int k=j+1;k<12;k++){W a=W(1)<<ids[i][j],b=W(1)<<ids[i][k],c=W(1)<<ids[j][k];tid[i][j][k]=tri.size();tri.push_back({a|b|c,a|c,b});}
 e=0;for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)be[i][j]=be[j][i]=e++;for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int k=j+1;k<8;k++){bt.push_back({i,j,k});btm.push_back((1<<be[i][j])|(1<<be[i][k])|(1<<be[j][k]));}
 Match m{};function<void(int,int)> rec=[&](int used,int k){if(used==255){matches.push_back(m);return;}int i=__builtin_ctz((~used)&255);for(int j=i+1;j<8;j++)if(!(used>>j&1)){m.p[k]={i,j};m.em^=1<<be[i][j];rec(used|(1<<i)|(1<<j),k+1);m.em^=1<<be[i][j];}};rec(0,0);
 for(int s=0;s<4096;s++)if(__builtin_popcount(s)==4){Part p;int a=0,b=0;for(int i=0;i<12;i++)if(s>>i&1)p.s[a++]=i;else p.b[b++]=i;parts.push_back(p);}
}
static int triid(int i,int j,int k){if(i>j)swap(i,j);if(j>k)swap(j,k);if(i>j)swap(i,j);return tid[i][j][k];}
extern "C" int find_matching(U low,U high,int*out,int limit,U seed){W val=W(low)|(W(high)<<64);bool good[220];for(int i=0;i<220;i++){auto t=tri[i];W v=val&t.edges;good[i]=v!=t.cyc1&&v!=t.cyc2;}
 int found=0;int off=seed%parts.size();for(int u=0;u<(int)parts.size();u++){auto&p=parts[(u+off)%parts.size()];array<vector<int>,4> options;int at[4][8][8];for(int a=0;a<4;a++){int em=0;for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){int q=triid(p.s[a],p.b[i],p.b[j]);at[a][i][j]=q;if(good[q])em|=1<<be[i][j];}for(int i=0;i<(int)matches.size();i++)if((matches[i].em&em)==matches[i].em)options[a].push_back(i);}
 array<int,4>order{0,1,2,3};sort(order.begin(),order.end(),[&](int i,int j){return options[i].size()<options[j].size();});if(options[order[0]].size()==0)continue;vector<pair<int,int>> btgood;for(int j=0;j<(int)bt.size();j++){auto a=bt[j];int q=triid(p.b[a[0]],p.b[a[1]],p.b[a[2]]);if(good[q])btgood.push_back({btm[j],q});}if(btgood.empty())continue;
 int sel[4];function<bool(int,int)> dfs=[&](int d,int used){if(d==4){for(auto[em,q]:btgood)if(!(em&used)){int k=0;for(int a=0;a<4;a++)for(auto [i,j]:matches[sel[a]].p)out[17*found+k++]=at[a][i][j];out[17*found+16]=q;found++;return true;}return false;}
 int a=order[d];for(int i:options[a])if(!(matches[i].em&used)){sel[a]=i;if(dfs(d+1,used|matches[i].em))return true;}return false;};dfs(0,0);if(found==limit)return found;
 }return found;}
