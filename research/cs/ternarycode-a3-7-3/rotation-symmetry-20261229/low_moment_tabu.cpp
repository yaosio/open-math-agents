// A different explicit pair-moment objective for fixed size100.
// Try to reach low-degree branch, while retaining exact pair conflict count as ultimate success.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;unsigned pk[N];vector<int>bad[N],d3[N];static unsigned short W[N][N];
int hd(int a,int b){unsigned z=pk[a]^pk[b];return __builtin_popcount((z|(z>>1))&0x5555);}
int main(int ac,char**av){int seed=atoi(av[1]),sec=atoi(av[2]),mu=atoi(av[3]);mt19937 rng(seed);for(int i=0;i<N;i++){int x=i;for(int j=0;j<7;j++)pk[i]|=(x%3)<<(2*j),x/=3;}for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){int d=hd(i,j);if(d<3)bad[i].push_back(j),bad[j].push_back(i),W[i][j]=W[j][i]=1;else if(d==3)d3[i].push_back(j),d3[j].push_back(i);}
 vector<int>A,base;array<bool,N>in{};array<int,N>cnt{},sc{},dc{},tabu{};int E=0,E3=0,iter=0;auto put=[&](int x){in[x]=1;A.push_back(x);E+=cnt[x];E3+=dc[x];for(int y:bad[x])cnt[y]++,sc[y]+=W[x][y];for(int y:d3[x])dc[y]++;};auto del=[&](int x){in[x]=0;E-=cnt[x];E3-=dc[x];for(int y:bad[x])cnt[y]--,sc[y]-=W[x][y];for(int y:d3[x])dc[y]--;auto i=find(A.begin(),A.end(),x);*i=A.back();A.pop_back();};auto save=[&](string path){ofstream f(path);for(int x:A)f<<x<<" ";f<<"\n";};for(int i=0,x;i<100;i++){cin>>x;assert(!in[x]);put(x);base.push_back(x);}int bestE=E,bestNear=E==1?E3:9999;vector<int>best=A;cout<<"start "<<E<<" E3 "<<E3<<" mu "<<mu<<endl;long long steps=0,one=0;auto st=chrono::steady_clock::now();
 while(chrono::duration<double>(chrono::steady_clock::now()-st).count()<sec){steps++;iter++;if(E==0){sort(A.begin(),A.end());for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(hd(A[i],A[j])>=3);save("/tmp/a373-low-moment-ANSWER.txt");cout<<"ANSWER "<<E3<<endl;return 0;}if(E==1){one++;if(E3<bestNear){bestNear=E3;best=A;save(string("/tmp/a373-low-moment-")+to_string(seed)+"-near.txt");cout<<"new near E3 "<<E3<<" step "<<steps<<endl;}}
  // Weight increases temporarily when violations repeat; E3 drives moves across plateaus.
  if(steps%40==0)for(int x:A)for(int y:bad[x])if(x<y&&in[y]&&W[x][y]<1000)W[x][y]++,W[y][x]++,sc[x]++,sc[y]++;
  int lam=mu;if((steps/20000)%4==3)lam=0;int x=-1,v=-1,n=0;if(rng()%100<8)x=A[rng()%100];else for(int a:A){int q=100*sc[a]+100*cnt[a]+lam*dc[a];if(q>v)v=q,x=a,n=1;else if(q==v&&rng()%++n==0)x=a;}
  del(x);int y=-1,b=INT_MAX,k=0;for(int a=0;a<N;a++)if(!in[a]&&a!=x){int newE=E+cnt[a];if(tabu[a]>iter&&newE>=bestE)continue;int q=100*sc[a]+100*cnt[a]+lam*dc[a];if(q<b)b=q,y=a,k=1;else if(q==b&&rng()%++k==0)y=a;}
  if(y<0)y=x;put(y);tabu[x]=iter+9+rng()%23;bestE=min(bestE,E);
  if(steps%50000==0)cout<<"steps "<<steps<<" conflicts "<<E<<" E3 "<<E3<<" best near "<<bestNear<<" near visits "<<one<<endl;
  if(steps%100000==0){while(!A.empty())del(A.back());for(int a:best)put(a);for(int i=0;i<N;i++){tabu[i]=0;for(int j:bad[i])if(i<j){int d=(W[i][j]-1)/2;W[i][j]-=d;W[j][i]-=d;if(in[i])sc[j]-=d;if(in[j])sc[i]-=d;}}}
 }
 cout<<"END steps "<<steps<<" bestE "<<bestE<<" best near E3 "<<bestNear<<" one "<<one<<endl;}
