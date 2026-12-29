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
int main(int argc,char**argv){nodecap=stoll(argv[1]);int cap=stoi(argv[2]);for(int i=0;i<N;i++){int q=i;for(int j=5;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<6;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d<=1)BALL[i].push_back(j);if(d==2)DD2[i].push_back(j);}
 for(int w=0;w<2187;w++){int q=w;for(int j=6;j>=0;j--)F7[w][j]=q%3,q/=3;for(int j=0;j<7;j++){int x=0;for(int k=0;k<7;k++)if(j!=k)x=3*x+F7[w][k];tail[w][j]=x;}}
 int nP;cin>>nP;vector<array<int,99>>P(nP);for(auto&A:P)for(int&w:A)cin>>w;
 unordered_set<Key,Hash>seen;long long all=0,distinct=0,allowed=0,zero=0,contrad=0,closed=0,unknown=0,tests=0,nbase=0,nafter=0;int minbase=99,maxbase=0;auto start=chrono::steady_clock::now();
 for(int p=0;p<nP;p++)for(int omit=0;omit<7;omit++){all++;Key k;vector<int>V;int cnt[N]={},ix[N];fill(ix,ix+N,-1);
  for(int w:P[p]){int x=tail[w][omit];assert(ix[x]<0);ix[x]=V.size();V.push_back(x);k.a[x/64]|=U(1)<<(x%64);for(int z:BALL[x])cnt[z]++;}
  if(!seen.insert(k).second)continue;distinct++;vector<int>X;
  for(int x=0;x<N;x++)if(!cnt[x]){bool ok=true;for(int z:BALL[x])if(cnt[z]>=3){ok=false;break;}if(ok)X.push_back(x);}
  allowed+=X.size();if(X.empty())zero++;
  if(tests<cap&&!X.empty()){Graph base;for(int i=0;i<99;i++){base.active.set(i);for(int j=i+1;j<99;j++)if(D[V[i]][V[j]]==2)base.adj[i].set(j),base.adj[j].set(i);}
   assert(base.reduce());int bn=base.active.count();nbase+=bn;minbase=min(minbase,bn);maxbase=max(maxbase,bn);
   for(int x:X){tests++;Graph G=base;G.active.set(99);for(int z:DD2[x])if(ix[z]>=0){int r=G.root(ix[z]);G.adj[99].set(r);G.adj[r].set(99);}
    if(!G.reduce()){contrad++;closed++;if(tests>=cap)break;continue;}nafter+=G.active.count();
    array<int,M>A;A.fill(7);deque<int>Q;int r=G.root(99);A[r]=1;Q.push_back(r);int v=first(G.adj[r]&G.active);if(v<M){A[v]=2;Q.push_back(v);}
    nodes=0;capped=false;bool ok=colorDFS(G,A,Q);totalNodes+=nodes;if(ok){auto W=V;W.push_back(x);save(G,W);}if(capped)unknown++;else closed++;if(tests>=cap)break;
   }
  }
  if(distinct%1000==0)cout<<"projections "<<all<<" distinct "<<distinct<<" zero "<<zero<<" eligible "<<allowed<<" tested "<<tests<<" contrad "<<contrad<<" closed "<<closed<<" unknown "<<unknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"END projections "<<all<<" distinct "<<distinct<<" zero "<<zero<<" eligible "<<allowed<<" tested "<<tests<<" contrad "<<contrad<<" closed "<<closed<<" unknown "<<unknown<<" nodes "<<totalNodes<<" minbase "<<minbase<<" maxbase "<<maxbase<<" sumBase "<<nbase<<" sumAfter "<<nafter<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
