// Bounded heuristic target packing in the mathematically filtered pool.
// Actual distance conflicts verified independently on any successful code.
#include<bits/stdc++.h>
using namespace std;
int hd(int a,int b){unsigned x=a^b;return __builtin_popcount((x|(x>>1))&0x5555);}
int main(int ac,char**av){ifstream f(av[1]);int n,d,M,K;f>>n>>d>>M>>K;vector<int>W(M);for(int&w:W)f>>w;string l;getline(f,l);while(getline(f,l)){istringstream r(l);int w;if(r>>w)W.push_back(w);}int N=W.size(),iters=atoi(av[2]),seed=atoi(av[3]);mt19937 r(seed);vector<vector<uint16_t>>edge(N,vector<uint16_t>(N));vector<vector<int>>adj(N);
for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(hd(W[i],W[j])<d){edge[i][j]=edge[j][i]=1;adj[i].push_back(j);adj[j].push_back(i);}
vector<int>cnt(N),weighted(N),tabuAdd(N),tabuDel(N),active;vector<bool>in(N);int E=0,EW=0,best=INT_MAX;auto t=chrono::steady_clock::now();
auto add=[&](int a){assert(!in[a]);E+=cnt[a];EW+=weighted[a];in[a]=true;active.push_back(a);for(int j:adj[a]){cnt[j]++;weighted[j]+=edge[a][j];}};
auto rem=[&](int a){assert(in[a]);E-=cnt[a];EW-=weighted[a];in[a]=false;auto p=find(active.begin(),active.end(),a);*p=active.back();active.pop_back();for(int j:adj[a]){cnt[j]--;weighted[j]-=edge[a][j];}};
auto save=[&](){ofstream g(best==0?"answer-"+to_string(n)+"-"+to_string(d)+"-pool-tabu.txt":"near-pool-"+to_string(seed)+".txt");for(int a:active){for(int i=0;i<n;i++)g<<(W[a]>>(2*i)&3);g<<"\n";}};
for(int i=0;i<M;i++)add(i);int b=M;for(int i=M;i<N;i++)if(cnt[i]<cnt[b])b=i;add(b);
int last=0;
for(int it=0;it<iters;it++){
 if(E<best){best=E;last=it;cout<<"best "<<best<<" iter "<<it<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;save();if(!best){for(int i:active)for(int j:active)if(i!=j)assert(hd(W[i],W[j])>=d);return 0;}}
 int bx=-1,by=-1,score=INT_MAX,es=INT_MAX,ties=0;
 // Weighted exact best swap; tie-break prefer actual conflict reduction.
 for(int y=0;y<N;y++)if(!in[y]){
  for(int x:active){
   int v=weighted[y]-weighted[x]-edge[x][y];int de=cnt[y]-cnt[x]-(edge[x][y]>0);
   if((tabuAdd[y]>it||tabuDel[x]>it)&&E+de>=best)continue;
   if(v<score||(v==score&&de<es)){score=v;es=de;bx=x;by=y;ties=1;}
   else if(v==score&&de==es&&r()%++ties==0){bx=x;by=y;}
  }
 }
 if(bx<0){bx=active[r()%active.size()];do by=r()%N;while(in[by]);}
 // Penalize currently conflicting edges at weighted local optima or
 // prolonged plateaus; update weighted neighbor sums incrementally.
 if(score>=0||it%100==0){
  for(int a:active)for(int b:active)if(a<b&&edge[a][b]&&edge[a][b]<100){edge[a][b]++;edge[b][a]++;weighted[a]++;weighted[b]++;EW++;}
 }
 rem(bx);add(by);tabuAdd[bx]=it+5+r()%15;tabuDel[by]=it+2+r()%7;
 if(it-last>2000&&it%2000==0){
  // Perturb current near code via several random ejections; retain
  // learned edge penalties to escape incumbent-plus-one-star traps.
  for(int j=0;j<5;j++){int x=active[r()%active.size()],y;do y=r()%N;while(in[y]);rem(x);add(y);}
 }
}
cout<<"DONE minimum actual conflicts "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
