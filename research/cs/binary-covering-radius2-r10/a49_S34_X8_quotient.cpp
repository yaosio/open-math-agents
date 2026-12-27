#include <bits/stdc++.h>
using namespace std;
int n,w,L,B[16],X[16],Y[16],T[16],E[16];
long long bn=0,bpass=0,yt=0,pass=0;
map<tuple<int,int,int>,long long> result;
int par[16][16];
void genY(int i){
 if(i==n){
  yt++;
  for(int j=0;j<n;++j){
   int s=31;
   for(int k=1;k<n;++k)s+=par[j][k]*Y[k];
   if(s<0||s%n)return;
   T[j]=s/n;
  }
  if(T[0]<8)return;
  int r0=0;
  for(int j=0;j<n;++j)r0+=B[j]*T[j];
  if(r0<512/n+L||r0>512/n+46)return;
  if(B[0]*T[0]>r0)return;
  for(int j=1;j<n;++j){
   int r=0;
   for(int k=0;k<n;++k)r+=B[k]*T[k^j];
   if(r<512/n||r>512/n+46-L)return;
  }
  pass++;result[{B[0],T[0],r0-512/n}]++;
  return;
 }
 for(int y=1;y<=13-X[i];y+=2)if(X[i]*y>=2*L-46&&X[i]*y<=46){
  Y[i]=y;genY(i+1);
 }
}
void genB(int i,int r){
 if(i==n-1){
  B[i]=r;bn++;
  for(int j=1;j<n;++j){
   int s=0;
   for(int k=0;k<n;++k)s+=par[j][k]*B[k];
   if(s<4||s>10)return;
   bool ok=false;
   for(int y=1;y<=13-s;y+=2)if(s*y>=2*L-46&&s*y<=46)ok=true;
   if(!ok)return;
   X[j]=s;
  }
  bpass++;genY(1);return;
 }
 for(int j=0;j<=r;++j){B[i]=j;genB(i+1,r-j);}
}
int main(){
 for(auto [d,l]:vector<pair<int,int>>{{5,38},{6,38},{6,35},{7,35}}){
  n=1<<(9-d);L=l;bn=bpass=yt=pass=0;result.clear();
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)par[i][j]=__builtin_parity(i&j)?-1:1;
  auto start=chrono::steady_clock::now();
  for(B[0]=8;B[0]<=18;++B[0])genB(1,18-B[0]);
  cout<<"rank "<<d<<" L "<<L<<" B "<<bn<<" Bpass "<<bpass<<" Y "<<yt<<" valid "<<pass<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
  for(auto [k,v]:result){auto [b,t,e]=k;cout<<b<<" "<<t<<" "<<e<<" "<<v<<"\n";}
 }
}
