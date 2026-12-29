#include "cadical.hpp"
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

bool colorable(Graph G,int fixed){array<int,M>A;A.fill(7);deque<int>Q;int r=G.root(fixed);A[r]=1;Q.push_back(r);int v=first(G.adj[r]&G.active);if(v<M){A[v]=2;Q.push_back(v);}nodes=0;capped=false;bool ok=colorDFS(G,A,Q);totalNodes+=nodes;return ok;}
void add(Graph&G,int i,int x,const int*ix){G.active.set(i);for(int z:DD2[x])if(ix[z]>=0){int r=G.root(ix[z]);G.adj[i].set(r);G.adj[r].set(i);}}

using namespace CaDiCaL;
struct Timer:Terminator{chrono::steady_clock::time_point deadline;bool terminate()override{return chrono::steady_clock::now()>=deadline;}};
void readcnf(Solver&s,const char*path){ifstream f(path);string line;while(getline(f,line)){if(line.empty()||line[0]=='c'||line[0]=='p')continue;istringstream in(line);int l;while(in>>l)s.add(l);}}
Graph buildG(const vector<int>&V){Graph G;for(int i=0;i<(int)V.size();i++){G.active.set(i);for(int j=0;j<i;j++)if(D[V[i]][V[j]]==2)G.adj[i].set(j),G.adj[j].set(i);}return G;}
bool reducebad(const vector<int>&V){auto G=buildG(V);return !G.reduce();}
bool independent(const vector<int>&V){auto G=buildG(V);array<int,M>A;A.fill(7);if(V.empty())return false;A[0]=1;nodes=0;capped=false;bool ok=colorDFS(G,A,{0});return !ok&&!capped;}
void cut(Solver&S,const vector<int>&V){for(int a:V)S.add(-a-1);S.add(0);}
string key(const vector<int>&V){string s;for(int x:V){s.push_back(char(x&255));s.push_back(char(x>>8));}return s;}
int main(int argc,char**argv){int secs=stoi(argv[1]),iters=stoi(argv[2]),batch=stoi(argv[3]);nodecap=100000;
 for(int i=0;i<N;i++){int q=i;for(int j=5;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<6;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;}
 Solver S;S.set("quiet",1);readcnf(S,argc>4?argv[4]:"/tmp/a373-puncture6-master.cnf");Timer tm;S.connect_terminator(&tm);mt19937 rng(20261229);
 if(argc>5){ifstream f(argv[5]);int n;f>>n;vector<int>q(99);for(int &w:q)f>>w;B unused;
  vector<int>V;for(int w:q)V.push_back(w/3);
  int a=-1,b=-1;for(int i:V)for(int j:V)if(D[i][j]==2){a=i;b=j;break;}assert(a>=0);
  array<int,6>p;int t=0;for(int j=0;j<6;j++)if(F[a][j]!=F[b][j])p[t++]=j;for(int j=0;j<6;j++)if(F[a][j]==F[b][j])p[t++]=j;
  set<int>T;for(int w:V){int x=0;for(int j:p){int d=(F[w][j]-F[a][j]+3)%3,e=(F[b][j]-F[a][j]+3)%3;x=3*x+(d*(e?e:1))%3;}T.insert(x);}
  assert(T.count(0)&&T.count(324));for(int i=0;i<N;i++)S.phase(T.count(i)?i+1:-i-1);
 }int E[N][N]={};ifstream ef("/tmp/a373-puncture6-orientation-edges.txt");int a,b,v;while(ef>>a>>b>>v)E[a][b]=v,E[b][a]=-v;
 unordered_set<string>known,cycles;ofstream out(argc>6?argv[6]:"/tmp/a373-puncture6-flux-cores.txt");long long total=0,dc=0,cycleCuts=0;auto start=chrono::steady_clock::now();
 for(int it=0;it<iters;it++){tm.deadline=chrono::steady_clock::now()+chrono::seconds(secs);int rc=S.solve();if(rc!=10){cout<<"MASTER status "<<rc<<" iteration "<<it<<" supportCuts "<<total<<" cycleCuts "<<cycleCuts<<endl;break;}vector<int>V;for(int i=0;i<N;i++)if(S.val(i+1)>0)V.push_back(i);assert(V.size()==100);auto G=buildG(V);vector<int>model(S.vars()+1);for(int x=1;x<=S.vars();x++)model[x]=S.val(x)>0?1:-1;auto value=[&](int x){return x>0?model[x]:-model[-x];};
  auto sign=[&](int i,int j){int z=E[V[i]][V[j]];assert(z);return value(z)>0?1:-1;};
  int par[M],pot[M];fill(par,par+M,-1);fill(pot,pot+M,-1);for(int i=0;i<M;i++)if(pot[i]<0){pot[i]=0;deque<int>q={i};while(!q.empty()){int u=q.front();q.pop_front();for(int w=first(G.adj[u]);w<M;w=G.adj[u]._Find_next(w))if(pot[w]<0){pot[w]=(pot[u]+sign(u,w)+3)%3;par[w]=u;q.push_back(w);}}}
  vector<vector<int>>bad;for(int i=0;i<M;i++)for(int j=G.adj[i]._Find_next(i);j<M;j=G.adj[i]._Find_next(j))if((pot[i]+sign(i,j)+3)%3!=pot[j]){
   vector<int>u,w;for(int k=i;k>=0;k=par[k])u.push_back(k);for(int k=j;k>=0;k=par[k])w.push_back(k);
   int l=-1;while(!u.empty()&&!w.empty()&&u.back()==w.back()){l=u.back();u.pop_back();w.pop_back();}assert(l>=0);u.push_back(l);reverse(w.begin(),w.end());u.insert(u.end(),w.begin(),w.end());assert(u.size()>=3);bad.push_back(u);
  }
  if(bad.empty()){for(int i=0;i<M;i++)answer[i]=pot[i];save(G,V);}
  auto H=G;bool diamond=!H.reduce();if(!diamond&&colorable(H,0))save(H,V);
  long long newCycle=0;for(auto&Q:bad){vector<int>C;for(int i:Q)C.push_back(V[i]);auto m=min_element(C.begin(),C.end());rotate(C.begin(),m,C.end());if(C[1]>C.back())reverse(C.begin()+1,C.end());string ky=key(C);int n=C.size();vector<int>L;for(int j=0;j<n;j++)L.push_back(E[C[j]][C[(j+1)%n]]);
   if(n<=9){if(!cycles.insert(ky).second)continue;for(int mask=0;mask<(1<<n);mask++){if((2*__builtin_popcount((unsigned)mask)-n)%3==0)continue;for(int x:C)S.add(-x-1);for(int j=0;j<n;j++)S.add((mask>>j&1)?-L[j]:L[j]);S.add(0);newCycle++;}}
   else{vector<int>sg;for(int l:L)sg.push_back(value(l)>0?1:-1);for(int a:{1,-1}){for(int x:C)S.add(-x-1);for(int j=0;j<n;j++)S.add(-a*sg[j]*L[j]);S.add(0);newCycle++;}}
  }cycleCuts+=newCycle;
  // Independently checked contraction support obstructions, isometric cuts,
  // in addition to exact conditional modular cycle constraints.
  long long newc=0;int core=0;if(diamond){dc++;vector<int>Q=V;shuffle(Q.begin(),Q.end(),rng);for(int i=0;i<(int)Q.size();){auto R=Q;R.erase(R.begin()+i);if(reducebad(R))Q=R;else i++;}sort(Q.begin(),Q.end());core=Q.size();assert(reducebad(Q));if(independent(Q)){out<<Q.size();for(int x:Q)out<<" "<<x;out<<"\n"<<flush;
   auto ins=[&](vector<int>R){sort(R.begin(),R.end());if(known.insert(key(R)).second){cut(S,R);newc++;}};ins(Q);
   for(int b=0;b<batch;b++){array<int,6>p={0,1,2,3,4,5},sg,tr;shuffle(p.begin(),p.end(),rng);for(int j=0;j<6;j++)sg[j]=1+rng()%2,tr[j]=rng()%3;int anchor=b%2==0?Q[rng()%Q.size()]:-1;vector<int>R;for(int x:Q){int y=0;for(int j=0;j<6;j++){int t=anchor<0?tr[j]:(3-sg[j]*F[anchor][p[j]]%3)%3;y=3*y+(sg[j]*F[x][p[j]]+t)%3;}R.push_back(y);}ins(R);}
  }}
  total+=newc;cout<<"iteration "<<it<<" badCycles "<<bad.size()<<" cycleCuts "<<newCycle<<" totalCycleCuts "<<cycleCuts<<" diamond "<<diamond<<" core "<<core<<" new "<<newc<<" total "<<total<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 S.disconnect_terminator();
}
