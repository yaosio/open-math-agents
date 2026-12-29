// Given a punctured 6D distance-two tail code, assigning the omitted trit
// is exactly proper 3-coloring of its tail-distance-two graph. Any neighbors
// shared by the two ends of an edge must receive the same third color:
// repeatedly contract these forced-equality classes, then solve by DSATUR.
// Tests all allowed extra tails for visited projections, no heuristic color
// restriction; a node cap remains UNKNOWN.
#include<bits/stdc++.h>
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

int main(int argc,char**argv){nodecap=stoll(argv[1]);int n;cin>>n;vector<array<int,99>>P(n);for(auto&a:P)for(int&w:a)cin>>w;
 for(int w=0;w<2187;w++){int z=w;for(int j=6;j>=0;j--)F7[w][j]=z%3,z/=3;}int contrad=0,closed=0,unknown=0,pos=0;
 for(auto &A:P){Graph G;for(int i=0;i<99;i++){G.active.set(i);for(int j=i+1;j<99;j++){int d=0;for(int k=0;k<7;k++)d+=F7[A[i]][k]!=F7[A[j]][k];if(d==3)G.adj[i].set(j),G.adj[j].set(i);}}
 if(!G.reduce()){contrad++;continue;}array<int,M>L;L.fill(7);int r=first(G.active);L[r]=1;nodes=0;capped=false;bool ok=colorDFS(G,L,{r});if(ok)pos++;else if(capped)unknown++;else closed++;
 }
 cout<<"parents "<<n<<" global D3 graph contradiction "<<contrad<<" search closed "<<closed<<" positive "<<pos<<" unknown "<<unknown<<endl;}
