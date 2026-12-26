#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <chrono>
#include <vector>
using namespace std;
using U=uint64_t;
int V[5][8], bit[64][4], rows[8][8], P[10], h;
vector<vector<int>> options[8][4];
U H;
long long nodes;
map<int,long long> hist;
int pc(unsigned x){return __builtin_popcount(x);}
void dfs(int row,int n,array<int,4> used,int dbl){
 ++nodes;
 if(row==8){
  assert(n==h);
  for(auto u:used)assert(u==255);
  U D=0;for(int i=0;i<h;i++)for(int j=0;j<i;j++)D|=U(1)<<(P[i]^P[j]);
  int missing=__builtin_popcountll(H&~D);hist[missing]++;
  if(!missing){cout<<"WITNESS h="<<h;for(int i=0;i<h;i++)cout<<" "<<P[i];cout<<endl;}
  return;
 }
 int nadd=(row==dbl?2:1);
 for(auto& G:options[row][nadd]){
  array<int,4> nxt=used;
  for(int x:G)for(int j=0;j<4;j++)nxt[j]|=bit[x][j];
  bool ok=true;for(int j=0;j<4;j++)if(pc(nxt[j])+h-n-nadd<8)ok=false;
  if(!ok)continue;
  int k=n;for(int x:G)P[k++]=x;
  dfs(row+1,k,nxt,dbl);
 }
}
void start(vector<int> p,int dbl){
 array<int,4> u={0,0,0,0};
 int n=0;for(int x:p){P[n++]=x;for(int j=0;j<4;j++)u[j]|=bit[x][j];}
 dfs(1,n,u,dbl);
}
int main(){
 int cases;cin>>cases;
 for(int c=0;c<cases;c++){
  for(auto& v:V)for(int& x:v)cin>>x;
  H=~U(0);for(auto& v:V)for(int x:v)H&=~(U(1)<<x);
  assert(__builtin_popcountll(H)==28);
  for(int i=0;i<5;i++){
   bool seen[64]={};int r=0;
   for(int x=0;x<64;x++)if(!seen[x]){
    int col=0;for(int t:V[i]){
     int y=x^t;assert(!seen[y]);seen[y]=true;
     if(i==0)rows[r][col++]=y;else bit[y][i-1]=1<<r;
    }
    r++;
   }
   assert(r==8);
  }
  for(int r=0;r<8;r++){
   options[r][1].clear();options[r][2].clear();
   for(int i=0;i<8;i++){
    options[r][1].push_back({rows[r][i]});
    for(int j=i+1;j<8;j++)options[r][2].push_back({rows[r][i],rows[r][j]});
   }
  }
  for(h=8;h<=10;h++){
   nodes=0;hist.clear();auto t=chrono::steady_clock::now();
   if(h==8)start({0},-1);
   if(h==9)for(int i=1;i<8;i++)start({0,rows[0][i]},-1);
   if(h==10){
    for(int i=1;i<8;i++)for(int j=i+1;j<8;j++)start({0,rows[0][i],rows[0][j]},-1);
    for(int i=1;i<8;i++)for(int r=1;r<8;r++)start({0,rows[0][i]},r);
   }
   cout<<"case "<<c<<" h="<<h<<" nodes="<<nodes<<" leaves-by-missing:";
   for(auto [a,b]:hist)cout<<" "<<a<<":"<<b;
   cout<<" time="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
  }
 }
}
