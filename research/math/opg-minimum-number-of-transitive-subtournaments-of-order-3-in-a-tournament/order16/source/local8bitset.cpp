// Independent exact K8 local capacity table over row-sorted orientations.
// S0=(4,5,6) transitive, no private vertex beats all S0; S4=(4,5,6,7).
#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <iostream>
#include <fstream>
#include <map>
#include <vector>
#include <chrono>
using namespace std;
using U=uint64_t;
struct Tri{array<int,3>v;uint32_t em;vector<U>ok;};
int main(int argc,char**argv){
 int pat=atoi(argv[1]);int e[8][8]={},k=0;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)e[i][j]=e[j][i]=k++;
 uint32_t fixed=0;for(int i=4;i<7;i++)for(int j=i+1;j<7;j++)fixed|=1u<<e[i][j];
 for(int i=4;i<7;i++)if(pat>>(i-4)&1)fixed|=1u<<e[i][7];
 vector<uint32_t>orient;
 // Enumerate canonical representatives by sorted four row values, not global labels.
 array<int,4> row{};
 function<void(int,int)>build=[&](int pos,int lo){
  if(pos==4){
   uint32_t mask=fixed;for(int v=0;v<4;v++)for(int s=4;s<8;s++)if(row[v]>>(s-4)&1)mask|=1u<<e[v][s];
   for(int b=0;b<64;b++){uint32_t x=mask;int q=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(b>>q++&1)x|=1u<<e[i][j];orient.push_back(x);}
   return;
  }
  for(int r=lo;r<16;r++)if((r&7)!=7){row[pos]=r;build(pos+1,r);}
 };build(0,0);
 size_t V=orient.size(),W=(V+63)/64;
 vector<Tri>tri;
 for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)for(int l=j+1;l<8;l++){
  Tri t{{i,j,l},(1u<<e[i][j])|(1u<<e[i][l])|(1u<<e[j][l]),vector<U>(W)};
  for(size_t m=0;m<V;m++){
   int deg[3]={};
   for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)deg[(orient[m]>>e[t.v[a]][t.v[b]]&1)?a:b]++;
   if(*max_element(deg,deg+3)==2)t.ok[m/64]|=U(1)<<(m%64);
  }
  tri.push_back(move(t));
 }
 vector<U> table[9][64],stack[9];for(int n=0;n<9;n++){stack[n].resize(W);for(int s=0;s<64;s++)table[n][s].resize(W);}
 fill(stack[0].begin(),stack[0].end(),~U(0));int packs=0;
 function<void(int,int,uint32_t)> rec=[&](int next,int n,uint32_t used){
  packs++;int sm=used>>22;
  for(size_t i=0;i<W;i++)table[n][sm][i]|=stack[n][i];
  if(n==8)return;
  for(int j=next;j<56;j++)if(!(used&tri[j].em)){
   for(size_t i=0;i<W;i++)stack[n+1][i]=stack[n][i]&tri[j].ok[i];
   rec(j+1,n+1,used|tri[j].em);
  }
 };rec(0,0,0);
 for(int n=0;n<9;n++)for(int bit=0;bit<6;bit++)for(int sm=0;sm<64;sm++)if(sm>>bit&1)
  for(size_t i=0;i<W;i++)table[n][sm][i]|=table[n][sm^(1<<bit)][i];
 for(int n=7;n>=0;n--)for(int sm=0;sm<64;sm++)for(size_t i=0;i<W;i++)table[n][sm][i]|=table[n+1][sm][i];
 map<array<uint8_t,64>,long long> hist;ofstream raw("tt3/results/local8-bitset-"+to_string(pat)+".bin",ios::binary);
 for(size_t m=0;m<V;m++){
  array<uint8_t,64>p{};
  for(int sm=0;sm<64;sm++)for(int n=8;n>=0;n--)if(table[n][sm][m/64]>>(m%64)&1){p[sm]=n;break;}
  hist[p]++;raw.write(reinterpret_cast<char*>(p.data()),64);
 }
 cerr<<"pattern "<<pat<<" orientations "<<V<<" shapes "<<packs<<" profiles "<<hist.size()<<"\n";
 for(auto&[p,n]:hist){cout<<n;for(auto x:p)cout<<" "<<int(x);cout<<"\n";}
}
