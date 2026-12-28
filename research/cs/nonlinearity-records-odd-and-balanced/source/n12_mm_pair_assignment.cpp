#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <random>
#include <ctime>
#include <vector>
using namespace std;
constexpr int N=64,INF=100000000;
int F[N][N],H[N][N],s[N],h[N][N],cost[N][N],match[N],sgn[N][N];
bool used[N*N];vector<int> D;
void change(int xy,int k){int x=xy%N,y=xy/N;s[y]+=k;for(int u=0;u<N;u++){int t=k*H[u][x];h[u][y]+=t;for(int v=0;v<N;v++)F[u][v]+=t*H[v][y];}}
int hungarian(){int a[N+1]={},b[N+1]={},p[N+1]={},way[N+1];for(int i=1;i<=N;i++){p[0]=i;int j0=0,mins[N+1];bool U[N+1]={};fill(mins,mins+N+1,INF);do{U[j0]=1;int i0=p[j0],delta=INF,j1=0;for(int j=1;j<=N;j++)if(!U[j]){int cur=cost[i0-1][j-1]-a[i0]-b[j];if(cur<mins[j]){mins[j]=cur;way[j]=j0;}if(mins[j]<delta){delta=mins[j];j1=j;}}if(!j1)return INF;for(int j=0;j<=N;j++){if(U[j]){a[p[j]]+=delta;b[j]-=delta;}else mins[j]-=delta;}j0=j1;}while(p[j0]!=0);do{int j1=way[j0];p[j0]=p[j1];j0=j1;}while(j0);}for(int j=1;j<=N;j++)match[p[j]-1]=j-1;return -b[0];}
int eval(){for(int u=0;u<N;u++){int w[N],total=0;for(int v=0;v<N;v++){int x=F[u][v],e=max(0,abs(x)-4);int z=e*e;total+=z;w[v]=x>=0?z:-z;}for(int t=1;t<N;t*=2)for(int j=0;j<N;j+=2*t)for(int i=j;i<j+t;i++){int x=w[i],y=w[i+t];w[i]=x+y;w[i+t]=x-y;}for(int y=0;y<N;y++){if(!s[y]){sgn[u][y]=w[y]>=0?1:-1;cost[u][y]=(total-abs(w[y]))/2;}else if(abs(h[u][y])==s[y]){sgn[u][y]=h[u][y]>0?1:-1;cost[u][y]=(total-sgn[u][y]*w[y])/2;}else{sgn[u][y]=0;cost[u][y]=INF/100;}}}return hungarian();}
void report(int best,int rep,int t){int viol=0,maxw=0;for(int u=0;u<N;u++){int y=match[u],s=sgn[u][y];if(!s)continue;for(int v=0;v<N;v++){int W=64*s*H[v][y]-2*F[u][v];viol+=abs(W)>72;maxw=max(maxw,abs(W));}}printf("best %d viol %d maxW %d rep %d step %d D",best,viol,maxw,rep,t);for(int z:D)printf(" %d",z);puts("");fflush(stdout);FILE*f=fopen("results/n12_mm_pair_best.txt","w");for(int z:D)fprintf(f,"%d ",z);fputs("\n",f);for(int u=0;u<N;u++)fprintf(f,"%d %d\n",match[u],sgn[u][match[u]]);fclose(f);}
int main(int argc,char**argv){int steps=argc>1?atoi(argv[1]):5000;for(int u=0;u<N;u++)for(int x=0;x<N;x++)H[u][x]=__builtin_parity(u&x)?-1:1;mt19937 r(1835);int global=INF;int init[]={3,4,6,7,9,10,16,18,23,25,27,29,30,31,32,34,35,36,37,38,39,42,43,44,47,48,50,51,52,53,56,57};for(int rep=0;rep<5;rep++){for(int z:D)change(z,-1);D.clear();vector<int> y(init,init+32);if(rep)shuffle(y.begin(),y.end(),r);for(int i=0;i<32;i++){int z=init[i]+64*y[i];D.push_back(z);change(z,1);}int score=eval();if(score<global){global=score;report(score,rep,0);}for(int t=0;t<steps;t++){int i=r()%32,j=r()%32;if(i==j)continue;int a=D[i],b=D[j],c=a%64+b/64*64,d=b%64+a/64*64;change(a,-1);change(b,-1);change(c,1);change(d,1);int sc=eval();double T=1.+80.*(1.-double(t)/steps);if(sc<=score || (r()%1000000)/1000000.<exp((score-sc)/T)){D[i]=c;D[j]=d;score=sc;if(sc<global){global=sc;report(sc,rep,t);if(!sc)return 0;}}else{change(c,-1);change(d,-1);change(a,1);change(b,1);} }}}