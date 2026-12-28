#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <random>
#include <vector>
#include <chrono>
using namespace std;
constexpr int N=16,NN=4096,INF=100000000;
struct B{unsigned g,s;};vector<B>bent;int8_t H[16][16],HC[NN][NN];int W[NN],cost[N][N],chosen[N][N],match[N];bool used[NN];vector<int>D;
void change(int xy,int k){for(int w=0;w<NN;w++)W[w]+=k*HC[xy][w];}
int hungarian(){int a[N+1]={},b[N+1]={},p[N+1]={},way[N+1];for(int i=1;i<=N;i++){p[0]=i;int j0=0,mins[N+1];bool U[N+1]={};fill(mins,mins+N+1,INF);do{U[j0]=1;int i0=p[j0],delta=INF,j1=0;for(int j=1;j<=N;j++)if(!U[j]){int cur=cost[i0-1][j-1]-a[i0]-b[j];if(cur<mins[j]){mins[j]=cur;way[j]=j0;}if(mins[j]<delta){delta=mins[j];j1=j;}}if(!j1)return INF;for(int j=0;j<=N;j++){if(U[j]){a[p[j]]+=delta;b[j]-=delta;}else mins[j]-=delta;}j0=j1;}while(p[j0]!=0);do{int j1=way[j0];p[j0]=p[j1];j0=j1;}while(j0);}for(int j=1;j<=N;j++)match[p[j]-1]=j-1;return -b[0];}
int eval(){int pos[N][N]={},neg[N][N]={};for(int d:D){int x=d&15,y=(d>>4)&15,z=d>>8;for(int u=0;u<16;u++)(H[u][x]<0?neg[u][y]:pos[u][y])|=1<<z;}
 for(int u=0;u<N;u++){int plus[N][N],diff[N][N];for(int t=0;t<N;t++)for(int y=0;y<N;y++){int a=0,b=0;for(int v=0;v<N;v++){int z=W[u+16*v+256*t]*H[v][y];if(z<-4)a+=(z+4)*(z+4);else if(z>4)b+=(z-4)*(z-4);}plus[y][t]=a;diff[y][t]=b-a;}
  for(int y=0;y<N;y++){if(pos[u][y]&neg[u][y]){cost[u][y]=INF/100;continue;}int base=0;for(int t=0;t<N;t++)base+=plus[y][t];int L[256]={},R[256]={};for(int i=1;i<256;i++){int k=__builtin_ctz(i);L[i]=L[i&(i-1)]+diff[y][k];R[i]=R[i&(i-1)]+diff[y][8+k];}int best=INF/100,k=-1;for(int i=0;i<(int)bent.size();i++){auto b=bent[i];if((b.g&pos[u][y])||((~b.g)&neg[u][y]))continue;int e=base+L[b.s&255]+R[b.s>>8];if(e<best){best=e;k=i;if(!e)break;}}cost[u][y]=best;chosen[u][y]=k;}}
 return hungarian();}
void report(int best,int rep,int t){int viol=0,maxw=0;for(int u=0;u<N;u++){int y=match[u],k=chosen[u][y];if(k<0)continue;for(int v=0;v<N;v++)for(int z=0;z<N;z++){int W0=(bent[k].s>>z&1?-64:64)*H[v][y];int w=abs(W0-2*W[u+16*v+256*z]);viol+=w>72;maxw=max(maxw,w);}}printf("best %d viol %d maxW %d rep %d step %d\n",best,viol,maxw,rep,t);fflush(stdout);FILE*f=fopen("results/n12_inner_bent_best.txt","w");for(int z:D)fprintf(f,"%d ",z);fputs("\n",f);for(int u=0;u<N;u++){int y=match[u],k=chosen[u][y];fprintf(f,"%d %d\n",y,k>=0?bent[k].g:-1);}fclose(f);}
int main(int argc,char**argv){int steps=argc>1?atoi(argv[1]):5000;for(int u=0;u<N;u++)for(int x=0;x<N;x++)H[u][x]=__builtin_parity(u&x)?-1:1;for(int u=0;u<NN;u++)for(int x=0;x<NN;x++)HC[x][u]=__builtin_parity(u&x)?-1:1;for(int g=0;g<(1<<16);g++){unsigned s=0;bool good=1;for(int u=0;u<16;u++){int w=0;for(int x=0;x<16;x++)w+=H[u][x]*(g>>x&1?-1:1);if(abs(w)!=4){good=0;break;}if(w<0)s|=1<<u;}if(good)bent.push_back({unsigned(g),s});}assert(bent.size()==896);mt19937 r(1837);int global=INF;int init[]={3,4,6,7,9,10,16,18,23,25,27,29,30,31,32,34,35,36,37,38,39,42,43,44,47,48,50,51,52,53,56,57};for(int rep=0;rep<6;rep++){for(int z:D){used[z]=0;change(z,-1);}D.clear();for(int x:init){int z=(x&15)+256*((x>>4)&1)+512*((x>>5)&1); // 6-dimensional flat in x,z, may be contained in a normal bent4 flat
 if(rep%3==1)z+=16*(r()%4);else if(rep%3==2)z+=16*(r()%16);D.push_back(z);used[z]=1;change(z,1);}int score=eval();if(score<global){global=score;report(score,rep,0);}for(int t=0;t<steps;t++){int i=r()%32,old=D[i],neo;do{if(r()%3==0)neo=(old&0xf0)|(r()%16)|((r()%16)<<8);else neo=r()%NN;}while(used[neo]);change(old,-1);change(neo,1);D[i]=neo;int sc=eval();double T=0.5+20.*(1.-double(t)/steps);if(sc<=score || (r()%1000000)/1000000.<exp((score-sc)/T)){used[old]=0;used[neo]=1;score=sc;if(sc<global){global=sc;report(sc,rep,t);if(!sc)return 0;}}else{D[i]=old;change(neo,-1);change(old,1);} }}}
