#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using B=array<U,16>;
int Q[1024],pol[1024][1024];
int main(){
 for(int r=0;r<=5;r++)for(int form=0;form<3;form++){
  if(form==1&&r==0||form==2&&r==5)continue;
  // r=number of nondegenerate planes. form0 hyperbolic,1 elliptic,2 balanced radical linear.
  int qweight=0;
  for(int x=0;x<1024;x++){int q=0;for(int j=0;j<r;j++)q^=((x>>(2*j))&1)*((x>>(2*j+1))&1);if(form==1)q^=(x&1)^((x>>1)&1);if(form==2)q^=(x>>(2*r))&1;Q[x]=q;qweight+=q;}
  B qmask{};for(int x=0;x<1024;x++)if(Q[x])qmask[x/64]|=U(1)<<(x%64);
  static B bm[1024];
  for(int t=0;t<1024;t++){bm[t].fill(0);for(int u=0;u<1024;u++){int b=Q[t]^Q[u]^Q[t^u];if(b)bm[t][u/64]|=U(1)<<(u%64);}}
  long long ct[3][9]{};
  for(int t=1;t<1024;t++)for(int u=t+1;u<1024;u++){
   int k=(bm[t][u/64]>>(u%64))&1;
   long long n[8]{};
   for(int z=0;z<16;z++){U a=bm[t][z],b=bm[u][z],q=qmask[z];for(int c=0;c<8;c++){U mask=((c&1)?a:~a)&((c&2)?b:~b)&((c&4)?q:~q);n[c]+=__builtin_popcountll(mask);}}
   for(int v:{0,t,u,t^u}){int c=((bm[t][v/64]>>(v%64))&1)+2*((bm[u][v/64]>>(v%64))&1)+4*Q[v];n[c]--;}
   for(int c=0;c<8;c++){int a=c&1,b=(c>>1)&1,qv=c>>2;
    int rank=(a||b||k)?2:0,kq=0;
    for(int i=1;i<8;i++){int i1=i&1,i2=(i>>1)&1,i3=(i>>2)&1;
     kq+=(i1*Q[t])^(i2*Q[u])^(i3*qv)^(i1*i2*k)^(i1*i3*a)^(i2*i3*b);}
    ct[rank][kq]+=n[c];
   }
  }
  cout<<r<<" "<<form<<" "<<qweight;long long tot=0;
  for(auto [rank,w]:vector<pair<int,int>>{{0,0},{0,4},{2,2},{2,4},{2,6}}){assert(ct[rank][w]%84==0);cout<<" "<<ct[rank][w]/84;tot+=ct[rank][w]/84;}
  cout<<" "<<tot<<"\n"<<flush;
 }
}
