// Independent exact local K7 profiles: bitsets over all orientations;
// intersect transitive-triple truth tables in each unordered disjoint pack.
// No code shared with local7.cpp. Raw output contains profile histogram.
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;using U=uint64_t;constexpr int V=1<<21,W=V/64;
struct Triple {array<int,3>v;unsigned edges;vector<U>ok;};
int main(int argc,char**argv){
 int en[7][7]={},e=0;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)en[i][j]=en[j][i]=e++;
 vector<Triple> tri;
 for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++){
  Triple t{{i,j,k},(1u<<en[i][j])|(1u<<en[i][k])|(1u<<en[j][k]),vector<U>(W)};
  for(int m=0;m<V;m++){
   // transitive iff some vertex has outdegree two (distinct edges).
   int deg[7]={};auto v=t.v;
   for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)deg[(m>>en[v[a]][v[b]]&1)?v[a]:v[b]]++;
   if(deg[i]==2||deg[j]==2||deg[k]==2)t.ok[m/64]|=1ull<<(m%64);
  }
  tri.push_back(move(t));
 }
 vector<U> table[8][8],stack[8];for(int k=0;k<8;k++){stack[k].resize(W);for(int s=0;s<8;s++)table[k][s].resize(W);}
 fill(stack[0].begin(),stack[0].end(),~U(0));int packs=0;
 function<void(int,int,unsigned)> rec=[&](int next,int k,unsigned used){
  packs++;int s=used>>18;
  for(int i=0;i<W;i++)table[k][s][i]|=stack[k][i];
  for(int j=next;j<35;j++)if(!(used&tri[j].edges)){
   for(int i=0;i<W;i++)stack[k+1][i]=stack[k][i]&tri[j].ok[i];
   rec(j+1,k+1,used|tri[j].edges);
  }
 };
 rec(0,0,0);cerr<<"pack count "<<packs<<"\n";
 // Convert exact used masks into allowed masks, and exact counts into >= counts.
 for(int k=0;k<8;k++)for(int bit=0;bit<3;bit++)for(int s=0;s<8;s++)if(s>>bit&1)
  for(int i=0;i<W;i++)table[k][s][i]|=table[k][s^(1<<bit)][i];
 for(int k=6;k>=0;k--)for(int s=0;s<8;s++)for(int i=0;i<W;i++)table[k][s][i]|=table[k+1][s][i];
 ofstream raw(argc>1?argv[1]:"local7-capacity.bin",ios::binary);map<array<int,8>,long long> hist[2];for(int m=0;m<V;m++){
  array<int,8>v{};for(int s=0;s<8;s++)for(int k=7;k>=0;k--)if(table[k][s][m/64]>>(m%64)&1){v[s]=k;break;}
  int bits=m>>18;bool cyc=bits==2||bits==5;hist[cyc][v]++;for(int x:v)raw.put(char(x));
 }
 for(int c=0;c<2;c++)for(auto [p,n]:hist[c]){cout<<c;for(int x:p)cout<<' '<<x;cout<<' '<<n<<'\n';}
}
