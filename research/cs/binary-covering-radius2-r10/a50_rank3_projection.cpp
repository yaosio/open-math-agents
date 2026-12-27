#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using VS=vector<V>;int k,m,L;int pop[8],sg[16][16];vector<int> rem;long long raw,can,pass;
int maxLine(int a,int b,int c,int L){
 int p=a/2+b/2+c/2,r=(a&1)+(b&1)+(c&1);if(p>=L)return 4*L;
 int bins=L-p;if(bins>=r)return 4*p+2*r;
 if(bins==1)return 4*p+(r==2?3:4);
 assert(bins==2&&r==3);return 4*p+5;
}
bool verify(const V& n,int k){
 int m=1<<k,L=16/m;
 // all Walsh characters of projected H and Y, annihilating image U
 for(int q=1;q<m;q++){
  int w[8]={};for(int y=0;y<8;y++)for(int x=0;x<m;x++)w[y]+=(y?2:1)*n[y*m+x]*sg[q][x];
  for(int u=0;u<8;u++){int a=0;for(int y=0;y<8;y++)a+=sg[u][y]*w[y];if(abs(a)>16)return false;}
 }
 auto conv=[&](int a,int b,int q){int z=0;for(int x=0;x<m;x++)z+=n[a*m+x]*n[b*m+(x^q)];return z;};
 for(int h=0;h<m;h++){
  int total=0;
  for(int y=0;y<8;y++){int c=conv(y,y,h);if(!h)c-=pop[y];total+=(y?2:1)*c;}
  if(total/2+(h?0:count_if(pop+1,pop+8,[](int x){return x>0;}))<8*L-(h==0))return false;
  for(int z=1;z<8;z++){
   int c[3],j=0;for(int a=1;a<8;a++){int b=a^z;if(a<b)c[j++]=conv(a,b,h);}assert(j==3);
   int e=conv(0,z,h);
   if(maxLine(c[0],c[1],c[2],L)+e<4*L)return false;
  }
 }
 return true;
}
bool canon1(const V&n){for(int u=0;u<8;u++)for(int b=0;b<2;b++){for(int y=0;y<8;y++){int i=(sg[u][y]<0)^b;if(n[2*y+i]<n[2*y])return false;if(n[2*y+i]>n[2*y])break;}}return true;}
int main(){for(int i=0;i<16;i++)for(int j=0;j<16;j++)sg[i][j]=1-2*(__builtin_popcount(i&j)&1);
 int id=0;while(cin>>pop[0]){pop[0]*=2;for(int i=1;i<8;i++)cin>>pop[i];if(pop[0]==14){int slack=pop[0]*(pop[0]-1)/2-127;for(int y=1;y<8;y++)slack+=pop[y]*(pop[y]-1)+(pop[y]>0);if(slack<=5){id++;continue;}}
  V n(16);raw=can=pass=0;function<void(int)> rec=[&](int y){if(y==8){raw++;if(!canon1(n))return;can++;if(!verify(n,1))return;pass++;cout<<"PROFILE "<<id;for(int x:n)cout<<" "<<x;cout<<'\n';return;}for(int a=0;a<=pop[y];a++){n[2*y]=a;n[2*y+1]=pop[y]-a;rec(y+1);}};rec(0);cerr<<"id "<<id++<<" raw "<<raw<<" canonical "<<can<<" pass "<<pass<<endl;
 }
}
