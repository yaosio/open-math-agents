// S34 r7 branch, E^2=98 equality; X7 Sidon forces rank5/6.
#include <bits/stdc++.h>
using namespace std;
int n,w,B[32],X[32],Y[32],T[32],sgn[32][32],typ[32][8],nt[32],g;
long long bn=0,bpass=0,yt=0,pass=0;map<tuple<int,int,int>,long long> result;
int cap=100000000;
bool stopped=false;
void genY(int i){
 if(stopped)return;
 if(i==n){
  ++yt;if(yt>cap){stopped=true;return;}
  for(int j=0;j<n;++j){int s=31;for(int k=1;k<n;++k)s+=sgn[j][k]*Y[k];if(s<0||s%n)return;T[j]=s/n;}
  if(T[0]<6)return;
  int centroid=0;for(int j=0;j<n;++j)if(T[j]%2)centroid^=j;if(centroid!=g)return;
  int r0=0;
  for(int j=0;j<n;++j)r0+=B[j]*T[j];
  if(r0<512/n+28||r0>512/n+46||B[0]*T[0]>r0)return;
  for(int j=1;j<n;++j){int r=0;for(int k=0;k<n;++k)r+=B[k]*T[k^j];if(r<512/n)return;}
  pass++;result[{B[0],T[0],r0-512/n}]++;return;
 }
 for(int j=0;j<nt[i];j++){Y[i]=typ[i][j];genY(i+1);}
}
void genB(int i,int r){
 if(stopped)return;
 if(i==n-1){
  B[i]+=r;bn++;
  bool good=true;
  for(int j=1;j<n;++j){int s=0;for(int k=0;k<n;++k)s+=sgn[j][k]*B[k];if(s==0||abs(s)>12){good=false;break;}X[j]=s;}
  if(good){
   bpass++;
   for(g=(n==32?1:0);g<n&&!stopped;g++){
    bool ok=true;
    for(int j=1;j<n;++j)if(abs(X[j])>=4&&abs(X[j])<=8 && X[j]*sgn[g][j]<0){ok=false;break;}
    if(!ok)continue;
    for(int j=1;j<n;++j){
     nt[j]=0;
     int x=X[j];
     for(int y=-13+abs(x);y<=13-abs(x);y++){
      if(x*y<10||x*y>46)continue;
      int yn=y*sgn[g][j];if((yn&3)!=3)continue;
      if((x*x-4*((x&3)==2))*(yn-3)*(yn+1)!=0)continue;
      typ[j][nt[j]++]=y;
     }
     if(!nt[j]){ok=false;break;}
    }
    if(ok)genY(1);
   }
  }
  B[i]-=r;return;
 }
 for(int j=0;j<=r&&!stopped;j++){B[i]+=j;genB(i+1,r-j);B[i]-=j;}
}
int main(){
 for(int d:{5,4}){
  n=1<<(9-d);bn=bpass=yt=pass=0;result.clear();stopped=false;fill(B,B+32,0);
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)sgn[i][j]=__builtin_parity(i&j)?-1:1;
  for(int i=1;i<n;i*=2)B[i]=1;
  auto now=chrono::steady_clock::now();
  for(B[0]=6;B[0]<=18-(9-d)&&!stopped;++B[0])genB(1,18-B[0]-(9-d));
  cout<<d<<" B "<<bn<<" Bpass "<<bpass<<" Y "<<yt<<" valid "<<pass<<" stopped "<<stopped<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
  for(auto [k,v]:result){auto [b,t,e]=k;cout<<b<<" "<<t<<" "<<e<<" "<<v<<"\n";}
 }
}
