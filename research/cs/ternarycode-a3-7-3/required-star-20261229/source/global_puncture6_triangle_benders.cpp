#include "cadical.hpp"
#include "triangle_potential_core.hpp"
#include "critical_motif_separation.hpp"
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
 Solver S;S.set("quiet",1);readcnf(S,argc>4?argv[4]:"/tmp/a373-puncture6-master.cnf");if(argc>7)readcnf(S,argv[7]);Timer tm;S.connect_terminator(&tm);mt19937 rng(20261229);

 if(argc>5){ifstream f(argv[5]);int n;f>>n;vector<int>q(99);for(int &w:q)f>>w;B unused;
  int a=-1,b=-1,z=-1;vector<int>V;int cp[7][7];for(int w=0;w<2187;w++){int digs[7],t=w;for(int j=6;j>=0;j--)digs[j]=t%3,t/=3;for(int j=0;j<7;j++){int x=0;for(int k=0;k<7;k++)if(k!=j)x=3*x+digs[k];tail[w][j]=x;}}
  for(int j=0;j<7&&a<0;j++){V.clear();for(int w:q)V.push_back(tail[w][j]);for(int i:V){vector<int>nbr;for(int k:V)if(D[i][k]==2)nbr.push_back(k);if(nbr.size()<7)continue;for(int k:nbr){for(int l:nbr)if(D[k][l]==2){bool share=false;for(int s=0;s<6;s++)if(F[k][s]==F[l][s]&&F[k][s]!=F[i][s])share=true;if(share){a=i;b=k;z=l;break;}}if(a>=0)break;}if(a>=0)break;}}
  assert(a>=0&&b>=0&&z>=0);array<int,6>p;int t=0;for(int j=0;j<6;j++)if(F[a][j]!=F[b][j]&&F[b][j]==F[z][j])p[t++]=j;assert(t==1);
  for(int j=0;j<6;j++)if(F[a][j]!=F[b][j]&&F[a][j]==F[z][j])p[t++]=j;assert(t==2);
  for(int j=0;j<6;j++)if(F[a][j]==F[b][j]&&F[a][j]!=F[z][j])p[t++]=j;assert(t==3);
  for(int j=0;j<6;j++)if(F[a][j]==F[b][j]&&F[a][j]==F[z][j])p[t++]=j;assert(t==6);
  set<int>T;for(int w:V){int x=0;for(int j:p){int d=(F[w][j]-F[a][j]+3)%3,e=(F[b][j]-F[a][j]+3)%3;if(!e)e=(F[z][j]-F[a][j]+3)%3;x=3*x+(d*(e?e:1))%3;}T.insert(x);}
  assert(T.count(0)&&T.count(324)&&T.count(270));for(int i=0;i<N;i++)S.phase(T.count(i)?i+1:-i-1);
 }unordered_set<string>known;ofstream out(argc>6?argv[6]:"/tmp/a373-puncture6-cores.txt");long long total=0,dc=0;auto start=chrono::steady_clock::now();
 for(int it=0;it<iters;it++){tm.deadline=chrono::steady_clock::now()+chrono::seconds(secs);int rc=S.solve();if(rc!=10){cout<<"MASTER status "<<rc<<" iteration "<<it<<" cuts "<<total<<endl;break;}vector<int>V;for(int i=0;i<N;i++)if(S.val(i+1)>0)V.push_back(i);assert(V.size()==100);auto G=buildG(V);bool c=!G.reduce();if(!c){if(colorable(G,0)){save(G,V);}if(capped){cout<<"color capped "<<it<<endl;break;}}
  vector<int>Q=V;auto raw=buildG(V);array<B,M>ad;for(int i=0;i<M;i++)ad[i]=raw.adj[i];auto cor=triangleForcedCore(ad,M);auto motifs=criticalMotifs(ad,M,1000);bool fromPot=false;if(cor.any()){vector<int>z;for(int i=first(cor);i<M;i=cor._Find_next(i))z.push_back(V[i]);if(independent(z)){Q=z;fromPot=true;}}bool diamond=reducebad(Q);dc+=diamond;shuffle(Q.begin(),Q.end(),rng);
  for(int i=0;i<(int)Q.size();){auto R=Q;R.erase(R.begin()+i);bool bad=diamond?reducebad(R):independent(R);if(bad)Q=R;else i++;}
  sort(Q.begin(),Q.end());assert(diamond?reducebad(Q):independent(Q));bool indep=independent(Q);if(!indep){cout<<"independent core capped; size "<<Q.size()<<endl;break;}
  out<<Q.size();for(int x:Q)out<<" "<<x;out<<"\n"<<flush;
  long long newc=0,sm=0;auto ins=[&](vector<int>R){sort(R.begin(),R.end());if(known.insert(key(R)).second){cut(S,R);newc++;}};
  ins(Q);
  for(auto&q:motifs){vector<int>R;for(int i=first(q);i<M;i=q._Find_next(i))R.push_back(V[i]);assert(independent(R));long long before=newc;ins(R);sm+=newc-before;
   for(int b=0;b<min(50,batch);b++){array<int,6>p={0,1,2,3,4,5},sg,tr;shuffle(p.begin(),p.end(),rng);for(int j=0;j<6;j++)sg[j]=1+rng()%2,tr[j]=rng()%3;int anchor=b%2==0?R[rng()%R.size()]:-1;vector<int>U;for(int x:R){int y=0;for(int j=0;j<6;j++){int t=anchor<0?tr[j]:(3-sg[j]*F[anchor][p[j]]%3)%3;y=3*y+(sg[j]*F[x][p[j]]+t)%3;}U.push_back(y);}ins(U);}
  }
  for(int b=0;b<batch;b++){array<int,6>p={0,1,2,3,4,5},sg,tr;shuffle(p.begin(),p.end(),rng);for(int j=0;j<6;j++)sg[j]=1+rng()%2,tr[j]=rng()%3;int anchor=b%2==0?Q[rng()%Q.size()]:-1;vector<int>R;for(int x:Q){int y=0;for(int j=0;j<6;j++){int t=anchor<0?tr[j]:(3-sg[j]*F[anchor][p[j]]%3)%3;y=3*y+(sg[j]*F[x][p[j]]+t)%3;}R.push_back(y);}ins(R);}
  total+=newc;cout<<"iteration "<<it<<" contraction "<<diamond<<" algebraicSeed "<<fromPot<<" motifs "<<motifs.size()<<" literalNew "<<sm<<" core "<<Q.size()<<" new "<<newc<<" total "<<total<<" contractionCount "<<dc<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 S.disconnect_terminator();
}
