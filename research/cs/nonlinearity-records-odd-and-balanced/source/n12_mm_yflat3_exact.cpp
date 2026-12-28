#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <unordered_set>
#include <vector>
#include <chrono>
using namespace std;using A=array<int,8>;using U=unsigned long long;
int H[8][8],best;long long nodes=0;unordered_set<U>vis;A signs,lo;int signmat[8][8];
void dfs(A &a,int E){++nodes;if(E<=best)return;U key=0;for(int i=0;i<8;i++)key|=U(a[i])<<(6*i);if(!vis.insert(key).second)return;int vmin=-1,sl=0;for(int v=0;v<8;v++){int W=0;for(int i=0;i<8;i++)W+=signmat[v][i]*a[i];if(W<sl-4){vmin=v;sl=W+4;}}
 if(vmin<0){best=E;return;}
 // A deficient row needs at least (-sl)/2 total decrement steps among its negative variables; if none, infeasible.
 for(int i=1;i<8;i++)if(a[i]>lo[i]&&signmat[vmin][i]<0){int x=a[i];a[i]-=2;dfs(a,E-4*x+4);a[i]=x;}
}
int inside(const A&S,int center){A s,a;int E=0;for(int i=0;i<8;i++){s[i]=S[i^center];lo[i]=s[i]&1;a[i]=min(s[i],S[center]+4);a[i]-=(a[i]^s[i])&1;E+=a[i]*a[i];}best=-1;for(int b=0;b<16;b++){signs.fill(1);int t=0;for(int i:{3,5,6,7}){signs[i]=((b>>t++)&1)?-1:1;}for(int v=0;v<8;v++)for(int i=0;i<8;i++)signmat[v][i]=signs[i]*H[v][i];vis.clear();dfs(a,E);if(best==E)break;}return best;}
int main(){for(int i=0;i<8;i++)for(int j=0;j<8;j++)H[i][j]=__builtin_parity(i&j)?-1:1;FILE*f=fopen("results/n12_yflat3_orbits.txt","r");int cnt=0,surv=0;A s;int X;while(fscanf(f,"%d %d %d %d %d %d %d %d %d",&s[0],&s[1],&s[2],&s[3],&s[4],&s[5],&s[6],&s[7],&X)==9){++cnt;A b;int T=56*X;for(int j=0;j<8;j++){b[j]=inside(s,j);if(b[j]<0){T=-100000;break;}T+=b[j];}if(T>=2048){++surv;printf("survive ");for(int x:s)printf("%d ",x);printf("|X=%d T=%d inside",X,T);for(int x:b)printf(" %d",x);puts("");}if(cnt%50==0){printf("progress %d survive %d nodes %lld\n",cnt,surv,nodes);fflush(stdout);}}printf("done %d survive %d nodes %lld\n",cnt,surv,nodes);}
