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

int pairID(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
void addmask(const vector<B>&W,B used,int l,vector<int>&out){
 const B*best=nullptr;for(const B&w:W)if(!(w&used).any()&&(!best||w.count()<best->count()))best=&w;
 if(!best){if(l==2){int i=first(used),j=used._Find_next(i);out.push_back(pairID(i,j));}else if(l==1){int i=first(used);for(int j=0;j<99;j++)if(j!=i)out.push_back(pairID(i,j));}else for(int j=0;j<99*98/2;j++)out.push_back(j);return;}
 if(l==2)return;
 for(int i=first(*best);i<99;i=best->_Find_next(i)){B u=used;u.set(i);addmask(W,u,l+1,out);}
}
int main(int argc,char**argv){nodecap=stoll(argv[1]);int cap=stoi(argv[2]);for(int i=0;i<N;i++){int q=i;for(int j=5;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<6;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d<=1)BALL[i].push_back(j);if(d==2)DD2[i].push_back(j);}
 for(int w=0;w<2187;w++){int q=w;for(int j=6;j>=0;j--)F7[w][j]=q%3,q/=3;for(int j=0;j<7;j++){int x=0;for(int k=0;k<7;k++)if(j!=k)x=3*x+F7[w][k];tail[w][j]=x;}}
 int nP;cin>>nP;vector<array<int,99>>P(nP);for(auto&A:P)for(int&w:A)cin>>w;
 unordered_set<Key,Hash>seen;long long distinct=0,del=0,early=0,eligible=0,contrad=0,closed=0,unknown=0,survive=0,pairs=0,pairContrad=0,pairUnknown=0,trips=0,tripContrad=0,tripUnknown=0;auto start=chrono::steady_clock::now();
 for(int p=0;p<nP&&(cap<=0||distinct<cap);p++)for(int omit=0;omit<7&&(cap<=0||distinct<cap);omit++){Key k;vector<int>V;B ball[N],adj[99];int ix[N];fill(ix,ix+N,-1);
  for(int w:P[p]){int x=tail[w][omit];assert(ix[x]<0);ix[x]=V.size();V.push_back(x);k.a[x/64]|=U(1)<<(x%64);for(int z:BALL[x])ball[z].set(ix[x]);}
  if(!seen.insert(k).second)continue;distinct++;
  for(int i=0;i<99;i++)for(int j=i+1;j<99;j++)if(D[V[i]][V[j]]==2)adj[i].set(j),adj[j].set(i);
  vector<int>cand[4851];
  for(int x=0;x<N;x++)if(ix[x]<0){vector<B>W;for(int i=first(ball[x]);i<99;i=ball[x]._Find_next(i)){B b;b.set(i);W.push_back(b);}if(W.size()>2)continue;
   for(int z:BALL[x])if(ball[z].count()==3)W.push_back(ball[z]);
   B nbr;for(int z:DD2[x])if(ix[z]>=0)nbr.set(ix[z]);for(int i=first(nbr);i<99;i=nbr._Find_next(i)){B ni=nbr&adj[i];for(int j=ni._Find_next(i);j<99;j=ni._Find_next(j)){B n=ni&adj[j];for(int k=n._Find_next(j);k<99;k=n._Find_next(k)){B b;b.set(i);b.set(j);b.set(k);W.push_back(b);}}}
   vector<int>ids;addmask(W,B(),0,ids);sort(ids.begin(),ids.end());ids.erase(unique(ids.begin(),ids.end()),ids.end());for(int id:ids)cand[id].push_back(x);
  }
  int cnt[N];for(int z=0;z<N;z++)cnt[z]=ball[z].count();
  for(int e=1;e<99;e++)for(int d=0;d<e;d++){del++;auto&cx=cand[pairID(d,e)];if(cx.size()<3){early++;continue;}eligible+=cx.size();int od=V[d],oe=V[e];ix[od]=ix[oe]=-1;for(int z:BALL[od])cnt[z]--;for(int z:BALL[oe])cnt[z]--;
   Graph base;for(int i=0;i<99;i++)if(i!=d&&i!=e){base.active.set(i);base.adj[i]=adj[i];base.adj[i].reset(d);base.adj[i].reset(e);}
   assert(base.reduce());vector<int>X;
   for(int x:cx){assert(!cnt[x]);Graph G=base;add(G,d,x,ix);if(!G.reduce()){contrad++;continue;}bool c=colorable(G,d);if(c||capped){X.push_back(x);survive++;unknown+=capped;}else closed++;}
   auto compat=[&](int x,int y){if(D[x][y]<2)return false;for(int z:BALL[x])if(D[z][y]<=1&&cnt[z]>=2)return false;return true;};
   int nx=X.size();vector<vector<int>>later(nx);
   for(int i=0;i<nx;i++)for(int j=i+1;j<nx;j++){int x=X[i],y=X[j];if(!compat(x,y))continue;pairs++;
    Graph G=base;add(G,d,x,ix);add(G,e,y,ix);if(D[x][y]==2)G.adj[d].set(e),G.adj[e].set(d);if(!G.reduce()){pairContrad++;continue;}bool c=colorable(G,e);if(c||capped){later[i].push_back(j);pairUnknown+=capped;}
   }
   for(int i=0;i<nx;i++)for(int j:later[i])for(int k:later[j])if(binary_search(later[i].begin(),later[i].end(),k)){int x=X[i],y=X[j],z=X[k];bool good=true;for(int q:BALL[x])if(D[q][y]<=1&&D[q][z]<=1&&cnt[q]>=1){good=false;break;}if(!good)continue;trips++;
    Graph G=base;add(G,d,x,ix);add(G,e,y,ix);add(G,99,z,ix);if(D[x][y]==2)G.adj[d].set(e),G.adj[e].set(d);if(D[x][z]==2)G.adj[d].set(99),G.adj[99].set(d);if(D[y][z]==2)G.adj[e].set(99),G.adj[99].set(e);if(!G.reduce()){tripContrad++;continue;}if(colorable(G,99)){auto W=V;W[d]=x;W[e]=y;W.push_back(z);save(G,W);}if(capped)tripUnknown++;
   }
   for(int z:BALL[od])cnt[z]++;for(int z:BALL[oe])cnt[z]++;ix[od]=d;ix[oe]=e;
  }
  if(distinct%25==0)cout<<"distinct "<<distinct<<" deleted "<<del<<" early "<<early<<" eligible "<<eligible<<" contrad "<<contrad<<" closed "<<closed<<" survivors "<<survive<<" unknown "<<unknown<<" pairs "<<pairs<<" pairContrad "<<pairContrad<<" pairUnknown "<<pairUnknown<<" triples "<<trips<<" tripContrad "<<tripContrad<<" tripUnknown "<<tripUnknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"END distinct "<<distinct<<" deleted "<<del<<" early "<<early<<" eligible "<<eligible<<" contrad "<<contrad<<" closed "<<closed<<" survivors "<<survive<<" unknown "<<unknown<<" pairs "<<pairs<<" pairContrad "<<pairContrad<<" pairUnknown "<<pairUnknown<<" triples "<<trips<<" tripContrad "<<tripContrad<<" tripUnknown "<<tripUnknown<<" nodes "<<totalNodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
