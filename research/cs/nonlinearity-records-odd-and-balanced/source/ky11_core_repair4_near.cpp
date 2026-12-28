#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <vector>
using namespace std;using U=uint64_t;using B4=array<U,4>;using B6=array<U,6>;
struct P{int a,b; B4 one,two;B6 two56;};
int f[2048],W[2048],bad[2048];B4 h60[2048];B6 h56[2048];
int sg(int x){return x<0?-1:1;}
int main(){FILE*fp=fopen("results/ky11_cores.txt","r");for(int seed=0;seed<5;seed++){for(auto&x:f)assert(fscanf(fp,"%d",&x)==1);copy(f,f+2048,W);for(int t=1;t<2048;t*=2)for(int j=0;j<2048;j+=2*t)for(int i=j;i<j+t;i++){int a=W[i],b=W[i+t];W[i]=a+b;W[i+t]=a-b;}int rows64[8],r60[215],r56[364],n64=0,n60=0,n56=0;for(int u=0;u<2048;u++){if(abs(W[u])==64)rows64[n64++]=u;else if(abs(W[u])==60)r60[n60++]=u;else if(abs(W[u])==56)r56[n56++]=u;assert(abs(W[u])<=64);}assert(n64==8&&n60==215&&n56==364&&W[0]==0);for(int x=0;x<2048;x++){auto b=[&](int u){return (__builtin_parity(x&u)?-1:1)*f[x]*sg(W[u])<0;};bad[x]=0;for(int j=0;j<8;j++)if(b(rows64[j]))bad[x]|=1<<j;h60[x].fill(0);h56[x].fill(0);for(int j=0;j<n60;j++)if(b(r60[j]))h60[x][j/64]|=1ULL<<(j%64);for(int j=0;j<n56;j++)if(b(r56[j]))h56[x][j/64]|=1ULL<<(j%64);}
 vector<P> groups[256];long long count=0,joins=0,first=0,second=0,sol=0;
 for(int x=0;x<2048;x++)if(f[x]==1)for(int y=0;y<2048;y++)if(f[y]==-1&&!(bad[x]&bad[y])){P p;p.a=x;p.b=y;for(int k=0;k<4;k++){p.one[k]=h60[x][k]|h60[y][k];p.two[k]=h60[x][k]&h60[y][k];}for(int k=0;k<6;k++)p.two56[k]=h56[x][k]&h56[y][k];groups[bad[x]|bad[y]].push_back(p);++count;}
 for(int m=0;m<256;m++)for(int n=m;n<256;n++)if(!(m&n)){joins+=groups[m].size()*groups[n].size();for(auto&p:groups[m])for(auto&q:groups[n]){if(p.a>=q.a&&m==n)continue;if(p.a==q.a||p.b==q.b)continue;bool ok=true;for(int k=0;k<4;k++)if((p.two[k]&q.one[k])||(p.one[k]&q.two[k])){ok=false;break;}if(!ok)continue;++first;for(int k=0;k<6;k++)if(p.two56[k]&q.two56[k]){ok=false;break;}int v[4]={p.a,p.b,q.a,q.b};bool actual=true;int violations=0;for(int u=0;u<2048;u++){int w=W[u];for(int x:v)w-=2*f[x]*(__builtin_parity(u&x)?-1:1);if(abs(w)>60){actual=false;++violations;}}printf("near core %d viol %d extras %d %d %d %d\n",seed,violations,p.a,p.b,q.a,q.b);if(ok)++second;if(actual){++sol;printf("FOUND seed%d %d %d %d %d\n",seed,p.a,p.b,q.a,q.b);}}}
 printf("core %d pairs %lld join upper %lld pass60 %lld pass56 %lld solutions %lld\n",seed,count,joins,first,second,sol);fflush(stdout);}}
