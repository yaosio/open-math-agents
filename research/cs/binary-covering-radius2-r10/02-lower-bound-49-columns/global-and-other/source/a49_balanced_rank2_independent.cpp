#include <bits/stdc++.h>
using namespace std;using I=long long;
constexpr I BIG=1LL<<60;
struct Bound{I lo=BIG,hi=-BIG;};
Bound T[3][17][200];
int d[8],o[8],origin[8];
I Hlo[8],Hhi[8],nu[8];
long long total=0,eligible=0,rejected=0;
int ch(int u,int v){return 1-2*(__builtin_popcount(u&v)&1);}
int phase(int u){return ((u&1)*bool(u&2))^bool(u&4);}
void add(int type,vector<int> n,vector<int> W,int s=0,int e=0,int f=0){
 I q=f;
 for(int i=0;i<(int)n.size();i++){int w=W[i];s+=n[i]*w;e+=n[i]*w*w;q+=(I)n[i]*w*w*w*w;}
 if(s%128||e%128||abs(s/128)>8||e/128>=200)return;
 Bound &a=T[type][s/128+8][e/128];a.lo=min(a.lo,q);a.hi=max(a.hi,q);
}
void check(){
 total++;
 for(int u=0;u<8;u++){
  int n=49;for(int h=1;h<8;h++)n+=2*d[h]*ch(u,h);
  if(n<0||n>=200)return;
  int type=(u==0?0:phase(u)?2:1);
  auto B=T[type][origin[u]+8][n];if(B.lo==BIG)return;
  Hlo[u]=B.lo;Hhi[u]=B.hi;nu[u]=n;
 }
 eligible++;
 // Compute every subgroup's quotient independently, by character restriction
 // equivalence: the vector of signs on all members of J.
 for(int J=255;J>0;J-=2){
  int b=__builtin_popcount((unsigned)J);if(b!=2&&b!=4&&b!=8)continue;
  bool ok=true;for(int i=0;i<8;i++)if(J>>i&1)for(int j=0;j<8;j++)if(J>>j&1)if(!(J>>(i^j)&1))ok=false;
  if(!ok)continue;
  map<int,vector<int>> C;
  for(int u=0;u<8;u++){int code=0;for(int h=0;h<8;h++)if((J>>h&1)&&ch(u,h)==-1)code|=1<<h;C[code].push_back(u);}
  int Q=1024/b;int D=0;for(int h=1;h<8;h++)if(J>>h&1)D+=d[h];
  I rhs=0;for(int u:C.at(0))rhs+=Hhi[u];
  rhs-=I(Q)*(49+2*D)*(49+2*D)+8LL*b*Q*(1176-D)-4LL*b*b*Q*(Q-1);
  I sum=0;
  for(auto [code,us]:C)if(code){
   I n=49,L=0;for(int h=1;h<8;h++)if(J>>h&1)n+=2*d[h]*(code>>h&1?-1:1);
   for(int u:us)L+=Hlo[u];L-=Q*n*n;sum+=L;
   if(L>rhs){rejected++;return;}
  }
  if(sum>(b-1)*rhs){rejected++;return;}
 }
 cerr<<"SURVIVOR\n";exit(1);
}
void generate(int h,int remaining){
 if(h==8){check();return;}
 int minimum=1;
 for(int a=0;a<8;a++)if(a<(a^h)&&o[a]&&o[a^h])minimum++;
 // minimum counts were one too high when any physical pair in origin. 
 int pairs=minimum-1;minimum=max(1,pairs);
 for(int t=minimum;t<=min(10,remaining-(7-h));t++){d[h]=t;generate(h+1,remaining-t);}
}
int main(){
 for(int a=0;a<=127;a++)for(int b=0;b<=127-a;b++)add(0,{a,b,127-a-b},{1,-7,9},49,2401,5764801);
 for(int a=0;a<=128;a++)for(int b=0;b<=128-a;b++)add(1,{a,b,128-a-b},{1,-7,9});
 for(int a=0;a<=128;a++)for(int b=0;b<=128-a;b++)for(int c=0;c<=128-a-b;c++)add(2,{a,b,c,128-a-b-c},{-11,-3,5,13});
 for(int mask=0;mask<256;mask++){
  for(int h=0;h<8;h++)o[h]=mask>>h&1;
  for(int u=0;u<8;u++){origin[u]=0;for(int h=0;h<8;h++)origin[u]+=o[h]*ch(u,h);}
  generate(1,15+__builtin_popcount((unsigned)mask));
 }
 cout<<"Independent table: "<<total<<" local distributions, "<<eligible<<" spectral candidates, "<<rejected<<" excluded, zero unresolved.\n";
}
