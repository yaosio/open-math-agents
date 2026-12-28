#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <chrono>
using namespace std;using U=uint64_t;using Bits=array<U,8>;
int W[3][512],A[3][512],Allow[8][8][8];Bits masks[3][512][16];long long profiles=0,balprof=0,compatible=0;
int maxneg(int a,int b,int c,int d){return a+b+c+d-2*min({a,b,c,d});}
bool affine(int p[4],int sh[4],int c){int basis[9]={},rhs[9]={};for(int u=0;u<512;u++){int sum=0,sgn=c;for(int i=0;i<4;i++){int w=W[p[i]][u^sh[i]];sum+=abs(w);sgn^=(w<0);}if(sum<=60)continue;int t=u,r=sgn^1;for(int i=8;i>=0&&t;i--)if((t>>i)&1){if(basis[i]){t^=basis[i];r^=rhs[i];}else{basis[i]=t;rhs[i]=r;t=0;r=0;break;}}if(r)return false;}return true;}
int main(){FILE*f=fopen("results/ky9_spectra.txt","r");for(int k=0;k<3;k++)for(int u=0;u<512;u++){assert(fscanf(f,"%d",&W[k][u])==1);A[k][u]=abs(W[k][u])/4;assert(A[k][u]%2&&A[k][u]<=7);}for(int a=1;a<=7;a+=2)for(int b=1;b<=7;b+=2)for(int c=1;c<=7;c+=2)for(int d=1;d<=7;d+=2)if(maxneg(a,b,c,d)<=15)Allow[a][b][c]|=1<<((d-1)/2);for(int k=0;k<3;k++)for(int u=0;u<512;u++)for(int m=1;m<16;m++)for(int t=0;t<512;t++)if(m&(1<<((A[k][u^t]-1)/2)))masks[k][u][m][t/64]|=1ULL<<(t%64);
for(int p0=0;p0<3;p0++)for(int p1=p0;p1<3;p1++)for(int p2=p1;p2<3;p2++)for(int p3=p2;p3<3;p3++){int p[4]={p0,p1,p2,p3};long long n0=profiles,b0=balprof,c0=compatible;for(int a=0;a<512;a++)for(int b=(p2==p1?a:0);b<512;b++){Bits B;B.fill(~0ULL);if(p3==p2){for(int x=0;x<b/64;x++)B[x]=0;B[b/64]&=~0ULL<<(b%64);}for(int u=0;u<512;u++){int m=Allow[A[p0][u]][A[p1][u^a]][A[p2][u^b]];if(m==15)continue;U any=0;for(int v=0;v<8;v++)any|=(B[v]&=masks[p3][u][m][v]);if(!any)break;}
 for(int v=0;v<8;v++){U bits=B[v];while(bits){int t=64*v+__builtin_ctzll(bits);bits&=bits-1;int sh[4]={0,a,b,t};++profiles;int paired=0;for(int i=1;i<4;i++)if(p[0]==p[i]&&sh[0]==sh[i]){int x=-1,y=-1;for(int j=1;j<4;j++)if(j!=i){if(x<0)x=j;else y=j;}if(p[x]==p[y]&&sh[x]==sh[y])paired=1;}assert(paired);int hi=0;for(int u=0;u<512;u++){int sm=0;for(int i=0;i<4;i++)sm+=abs(W[p[i]][u^sh[i]]);hi+=sm>60;}assert(hi>256);int poss=0;for(int s=0;s<16;s++){int sum=0;for(int i=0;i<4;i++)sum+=(s>>i&1?-1:1)*W[p[i]][sh[i]];if(!sum)poss|=1<<__builtin_parity(unsigned(s));}if(!poss)continue;++balprof;for(int c=0;c<2;c++)if((poss>>c&1)&&affine(p,sh,c)){++compatible;printf("FOUND p %d %d %d %d sh %d %d %d %d parity %d\n",p0,p1,p2,p3,0,a,b,t,c);fflush(stdout);}}}}
 printf("types %d%d%d%d mag compatible %lld balanced signs %lld affine feasible %lld\n",p0,p1,p2,p3,profiles-n0,balprof-b0,compatible-c0);fflush(stdout);}printf("TOTAL %lld %lld %lld\n",profiles,balprof,compatible);}
