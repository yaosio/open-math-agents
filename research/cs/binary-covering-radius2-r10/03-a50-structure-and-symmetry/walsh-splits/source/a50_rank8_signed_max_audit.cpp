#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,4>;
M all{~0ULL,~0ULL,~0ULL,~0ULL};
void setb(M&m,int x){m[x>>6]|=1ULL<<(x&63);} bool has(M m,int x){return m[x>>6]>>(x&63)&1;}
M un(M a,M b){for(int i=0;i<4;i++)a[i]|=b[i];return a;}
M sub(M a,M b){for(int i=0;i<4;i++)a[i]&=~b[i];return a;}
M inter(M a,M b){for(int i=0;i<4;i++)a[i]&=b[i];return a;}
int pc(M a){int r=0;for(U z:a)r+=__builtin_popcountll(z);return r;}
int first(M a){for(int i=0;i<4;i++)if(a[i])return i*64+__builtin_ctzll(a[i]);return -1;}
M mask[256],by[256],conf[256],DT;vector<int>T,L;
long long nodes,leaves;int mx;bool signedMode;
void dfs(M rem,M live,M DD,int c){
 nodes++;
 int k=(int)L.size(),need=(pc(rem)+15)/16;
 // Adding r points can contribute at most r*k+r*(r-1)/2 new differences.
 // Independent audit: no cardinality pruning.
 if(first(rem)<0){if(!signedMode||c==0){leaves++;mx=max(mx,pc(DD));}return;}
 int n=257;M choices{};
 for(int v=0;v<4;v++)for(U z=rem[v];z;z&=z-1){
  int x=v*64+__builtin_ctzll(z);M v2=inter(by[x],live);int s=pc(v2);if(s<n){choices=v2;n=s;if(n==0)goto done;}
 }
 done:
 for(int v=0;v<4;v++)for(U z=choices[v];z;z&=z-1){
  int x=v*64+__builtin_ctzll(z);M D=DD;for(int y:L)if(!has(DT,x^y))setb(D,x^y);
  L.push_back(x);dfs(sub(rem,mask[x]),sub(live,conf[x]),D,c^x);L.pop_back();
 }
}
int run(vector<vector<int>> F,bool sign){
 mx=0;nodes=leaves=0;signedMode=sign;
 for(auto f:F){
  M touched{},live{},D{};int c=0;
  for(int x:f){touched=un(touched,mask[x]);c^=x;for(int y:f)if(!has(DT,x^y))setb(D,x^y);}
  for(int x=1;x<256;x++)if(pc(inter(mask[x],touched))==0)setb(live,x);
  L=f;dfs(sub(all,touched),live,D,c);
 }
 cerr<<(sign?"S":"P")<<" max "<<mx<<" nodes "<<nodes<<" improvingLeaves "<<leaves<<" ";
 return mx;
}
int main(){ifstream in("a50-rank8-signed-seeds.in");int id,n;while(in>>id>>n){T.resize(16);for(int&x:T)in>>x;vector<vector<int>>F(n);for(auto&f:F){int k;in>>k;f.resize(k);for(int&x:f)in>>x;}
 DT={};for(int x:T)for(int y:T)setb(DT,x^y);
 for(int x=0;x<256;x++){mask[x]={};by[x]={};conf[x]={};for(int y:T)setb(mask[x],x^y);}
 for(int x=0;x<256;x++)for(int y=0;y<256;y++){if(has(mask[y],x))setb(by[x],y);if(pc(inter(mask[x],mask[y])))setb(conf[x],y);}
 cerr<<"id "<<id<<" DT "<<pc(DT)<<" ";int s=run(F,true),p=run({{0}},false);cerr<<"bounds "<<pc(DT)+2*s<<" "<<pc(DT)+s+p+16<<endl;
 }}
