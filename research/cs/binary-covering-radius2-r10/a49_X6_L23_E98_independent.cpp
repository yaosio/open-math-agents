#include <bits/stdc++.h>
using namespace std;
int n,L,B[32],X[32],Y[32],T[32],sgn[32][32],g,ord[32];
pair<int,int> typ[32][16];int nt[32],limit;
long long bn,bpass,yt,pass;
map<int,long long> spectrum;
map<tuple<int,int,int,int>,long long> prof;
const long long cap=500000000;bool stopped=false;
void genY(int i,int budget){
 if(stopped)return;
 if(i==n){
  if(++yt>cap){stopped=true;return;}
  T[0]=31;for(int j=1;j<n;j++)T[j]=Y[j];
  for(int k=1;k<n;k*=2)for(int j=0;j<n;j+=2*k)for(int m=0;m<k;m++){int a=T[j+m],b=T[j+m+k];T[j+m]=a+b;T[j+m+k]=a-b;}
  for(int j=0;j<n;j++){if(T[j]<0||T[j]%n)return;T[j]/=n;}
  if(T[0]<6)return;
  int centroid=0;for(int j=0;j<n;++j)if(T[j]%2)centroid^=j;if(centroid!=g)return;
  int r0=0;for(int j=0;j<n;++j)r0+=B[j]*T[j];
  if(r0<512/n+L||r0>512/n+46||B[0]*T[0]>r0)return;
  for(int j=1;j<n;++j){int r=0;for(int k=0;k<n;++k)r+=B[k]*T[k^j];if(r<512/n)return;}
  assert(g==0);pass++;spectrum[limit-budget]++;prof[{B[0],T[0],r0-512/n,limit-budget}]++;return;
 }
 int k=ord[i];
 for(int j=0;j<nt[k];j++)if(typ[k][j].second<=budget){Y[k]=typ[k][j].first;genY(i+1,budget-typ[k][j].second);}
}
void genB(int i,int r){
 if(stopped)return;
 if(i==n-1){
  B[i]+=r;bn++;
  bool good=true;
  for(int k=2;k<n;k*=2)if(B[k]<B[k/2]){good=false;break;}
  if(good){
   copy(B,B+n,X);
   for(int k=1;k<n;k*=2)for(int j=0;j<n;j+=2*k)for(int m=0;m<k;m++){int a=X[j+m],b=X[j+m+k];X[j+m]=a+b;X[j+m+k]=a-b;}
   int zeros=0;for(int j=1;j<n;++j)if((X[j]==0&&++zeros>1)||abs(X[j])>12){good=false;break;}
  }
  if(good){bpass++;
   for(g=0;g<n&&!stopped;g++){
    bool ok=true;int minimum=0;
    for(int j=1;j<n;++j){
     nt[j]=0;int x=X[j],best=999;
     for(int y=-13+abs(x);y<=13-abs(x);y++){
      if(x*y<2*L-46||x*y>46)continue;
      int yn=y*sgn[g][j];if((yn&3)!=3)continue;
      int p=(x*x-4*((x&3)==2))*(yn-3)*(yn+1);assert(p%512==0&&p>=0);p/=512;
      if(p>limit)continue;typ[j][nt[j]++]={y,p};best=min(best,p);
     }
     if(!nt[j]||(minimum+=best)>limit){ok=false;break;}
    }
    if(ok){for(int j=1;j<n;++j)ord[j]=j;sort(ord+1,ord+n,[](int a,int b){return nt[a]<nt[b];});genY(1,limit);}
   }
  }
  B[i]-=r;return;
 }
 for(int j=0;j<=r&&!stopped;j++){B[i]+=j;genB(i+1,r-j);B[i]-=j;}
}
int main(){
 for(auto [d,l]:vector<pair<int,int>>{{5,23}}){
  n=1<<(9-d);L=l;limit=0;bn=bpass=yt=pass=0;stopped=false;spectrum.clear();prof.clear();fill(B,B+32,0);
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)sgn[i][j]=__builtin_parity(i&j)?-1:1;
  for(int i=1;i<n;i*=2)B[i]=1;
  auto now=chrono::steady_clock::now();
  for(B[0]=6;B[0]<=18-(9-d)&&!stopped;++B[0])genB(1,18-B[0]-(9-d));
  cout<<d<<" L "<<L<<" B "<<bn<<" Bpass "<<bpass<<" Y "<<yt<<" valid "<<pass<<" stopped "<<stopped<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
  for(auto [p,v]:spectrum)cout<<"cost "<<p<<" "<<v<<"; ";cout<<endl;
  if(!stopped)for(auto [k,v]:prof){auto [b,t,e,p]=k;cout<<b<<" "<<t<<" "<<e<<" "<<p<<" "<<v<<"\n";}
 }
}
