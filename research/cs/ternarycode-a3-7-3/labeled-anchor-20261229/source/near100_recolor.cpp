// Given a punctured 6D distance-two tail code, assigning the omitted trit
// is exactly proper 3-coloring of its tail-distance-two graph. Any neighbors
// shared by the two ends of an edge must receive the same third color:
// repeatedly contract these forced-equality classes, then solve by DSATUR.
// Tests all allowed extra tails for visited projections, no heuristic color
// restriction; a node cap remains UNKNOWN.
#include<bits/stdc++.h>
#include "triangle_potential_core.hpp"
using namespace std;constexpr int N=729,M=100;using B=bitset<M>;using U=uint64_t;int F[729][6],D[729][729],F7[2187][7],tail[2187][7];vector<int>BALL[N],DD2[N];
struct Key{array<U,12>a{};bool operator==(const Key&o)const{return a==o.a;}};struct Hash{size_t operator()(const Key&k)const{U z=0xcbf29ce484222325ULL;for(U x:k.a)z=(z^x)*0x100000001b3ULL;return z;}};
int first(const B&q){return q._Find_first();}
struct Graph{B adj[M],active;int p[M];Graph(){for(int i=0;i<M;i++)p[i]=i;}int root(int i){return p[i]==i?i:p[i]=root(p[i]);}
 bool merge(int a,int b){a=root(a);b=root(b);if(a==b)return true;if(adj[a][b])return false;if(a>b)swap(a,b);p[b]=a;B q=adj[b]&active;for(int v=first(q);v<M;v=q._Find_next(v)){adj[v].reset(b);adj[v].set(a);adj[a].set(v);}adj[a].reset(a);adj[a].reset(b);adj[b].reset();active.reset(b);return true;}
 bool reduce(){bool change=true;while(change){change=false;for(int a=first(active);a<M&&!change;a=active._Find_next(a)){B q=adj[a]&active;for(int b=q._Find_next(a);b<M;b=q._Find_next(b)){B c=adj[a]&adj[b]&active;if(c.count()<2)continue;int r=first(c);for(int v=c._Find_next(r);v<M;v=c._Find_next(v)){if(!merge(r,v))return false;}change=true;break;}}}return true;}
};
long long nodes,nodecap,totalNodes;bool capped;int answer[M];
bool colorDFS(const Graph&G,array<int,M>A,deque<int>Q){
 if(++nodes>nodecap){capped=true;return false;}
 while(!Q.empty()){int i=Q.front();Q.pop_front();if(__builtin_popcount((unsigned)A[i])!=1)continue;B q=G.adj[i]&G.active;
  for(int j=first(q);j<M;j=q._Find_next(j)){int m=A[j]&~A[i];if(!m)return false;if(m!=A[j]){A[j]=m;if(__builtin_popcount((unsigned)m)==1)Q.push_back(j);}}}
 int best=-1,bn=4,bd=-1;for(int i=first(G.active);i<M;i=G.active._Find_next(i)){int n=__builtin_popcount((unsigned)A[i]);int d=G.adj[i].count();if(n>1&&(n<bn||(n==bn&&d>bd)))best=i,bn=n,bd=d;}
 if(best<0){for(int i=first(G.active);i<M;i=G.active._Find_next(i))answer[i]=__builtin_ctz((unsigned)A[i]);return true;}
 for(int q=A[best];q;q&=q-1){auto Z=A;Z[best]=q&-q;if(colorDFS(G,Z,{best}))return true;if(capped)return false;}return false;
}
void save(Graph G,const vector<int>&V){vector<array<int,7>>W;for(int i=0;i<100;i++){array<int,7>w;for(int j=0;j<6;j++)w[j]=F[V[i]][j];w[6]=answer[G.root(i)];W.push_back(w);}
 for(int i=0;i<100;i++)for(int j=0;j<i;j++){int d=0;for(int k=0;k<7;k++)d+=W[i][k]!=W[j][k];assert(d>=3);}ofstream f("/tmp/a373-ANSWER.txt");for(auto&w:W){for(int a:w)f<<a;f<<"\n";}cout<<"ANSWER VERIFIED"<<endl;exit(0);}

bool colorable(Graph G,int fixed){array<int,M>A;A.fill(7);deque<int>Q;int r=G.root(fixed);A[r]=1;Q.push_back(r);int v=first(G.adj[r]&G.active);if(v<M){A[v]=2;Q.push_back(v);}nodes=0;capped=false;bool ok=colorDFS(G,A,Q);totalNodes+=nodes;return ok;}
void add(Graph&G,int i,int x,const int*ix){G.active.set(i);for(int z:DD2[x])if(ix[z]>=0){int r=G.root(ix[z]);G.adj[i].set(r);G.adj[r].set(i);}}

bool ck(const Graph&G){auto H=G;return H.reduce()&&colorable(H,first(H.active));}
Graph build(const vector<int>&V,int del=-1){Graph G;for(int i=0;i<100;i++)if(i!=del){G.active.set(i);for(int j=0;j<i;j++)if(j!=del&&D[V[i]][V[j]]==2)G.adj[i].set(j),G.adj[j].set(i);}return G;}
int main(int argc,char**argv){nodecap=stoll(argv[1]);for(int i=0;i<N;i++){int q=i;for(int j=5;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<6;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d<=1)BALL[i].push_back(j);if(d==2)DD2[i].push_back(j);}
 for(int w=0;w<2187;w++){int q=w;for(int j=6;j>=0;j--)F7[w][j]=q%3,q/=3;for(int j=0;j<7;j++){int x=0;for(int k=0;k<7;k++)if(j!=k)x=3*x+F7[w][k];tail[w][j]=x;}}
 int n;cin>>n;vector<array<int,100>>P(n);for(auto&A:P)for(int&w:A)cin>>w;
 long long proj=0,direct=0,del=0,prune=0,basebad=0,baseunknown=0,eligible=0,contrad=0,unknown=0;auto st=chrono::steady_clock::now();
 for(auto&A:P)for(int j=0;j<7;j++){vector<int>V;int ix[N],cnt[N]={};fill(ix,ix+N,-1);for(int w:A){int x=tail[w][j];ix[x]=V.size();V.push_back(x);for(int z:BALL[x])cnt[z]++;}proj++;B must;must.set();bool bad=false;for(int i=0;i<100;i++)for(int k=0;k<i;k++)if(D[V[i]][V[k]]<2){bad=true;B u;u.set(i).set(k);must&=u;}
  if(!bad){direct++;Graph G=build(V);Graph H=G;if(H.reduce()&&colorable(H,0))save(H,V);array<B,M>ad;for(int i=0;i<100;i++)ad[i]=G.adj[i];auto c=triangleForcedCore(ad,100);if(c.any())must&=c;}
  for(int d=0;d<100;d++){if(!must[d]){prune++;continue;}del++;Graph base=build(V,d);bool c=base.reduce();if(!c){basebad++;continue;}if(!colorable(base,first(base.active))){if(capped)baseunknown++;else basebad++;if(!capped)continue;}
   int old=V[d],oldix=ix[old];ix[old]=-1;for(int a=0;a<100;a++)if(a!=d&&V[a]==old)ix[old]=a;for(int z:BALL[old])cnt[z]--;for(int x=0;x<N;x++)if(x!=old&&!cnt[x]){bool ok=true;for(int z:BALL[x])if(cnt[z]>=3){ok=false;break;}if(!ok)continue;eligible++;Graph G=base;add(G,d,x,ix);if(!G.reduce()){contrad++;continue;}if(colorable(G,d)){auto U=V;U[d]=x;save(G,U);}if(capped)unknown++;}
   for(int z:BALL[old])cnt[z]++;ix[old]=oldix;
  }
 }cout<<"END projections "<<proj<<" direct "<<direct<<" deletion choices "<<del<<" pruned "<<prune<<" basebad "<<basebad<<" baseunknown "<<baseunknown<<" eligible "<<eligible<<" contrad "<<contrad<<" unknown "<<unknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
