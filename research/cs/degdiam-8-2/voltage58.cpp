// Z7-voltage family on seven 7-vertex fibers, with one double-attached fiber.
// Root + 8 fixed neighbors + 49 fiber vertices = 58; all degrees eight.
#include<bits/stdc++.h>
using namespace std;struct Edge{int u,v,a=-1;};vector<Edge>E;vector<int>idx[7][7];int used[7]{};long long nodes=0,complete=0,pruned=0;auto st=chrono::steady_clock::now();
int mod(int x){x%=7;return x<0?x+7:x;}
int options(int e,int from){auto x=E[e];if(x.a>=0)return 1<<(from==x.u?x.a:mod(-x.a));int m=0;for(int a=1;a<7;a++)if(!(used[x.u]>>a&1)&&!(used[x.v]>>mod(-a)&1))m|=1<<(from==x.u?a:mod(-a));return m;}
int sums(int A,int B){int m=0;for(int a=0;a<7;a++)if(A>>a&1)for(int b=0;b<7;b++)if(B>>b&1)m|=1<<mod(a+b);return m;}
bool prune(){for(int i=1;i<7;i++)for(int j=i+1;j<7;j++){
 int possible=0,fixed=0,unknown=0;
 auto add=[&](int m){possible|=m;if(__builtin_popcount((unsigned)m)==1)fixed|=m;else unknown++;};
 for(int e:idx[i][j])add(options(e,i));
 for(int k=0;k<7;k++)if(k!=i&&k!=j)for(int e:idx[i][k])for(int f:idx[k][j])add(sums(options(e,i),options(f,k)));
 if(possible!=127||__builtin_popcount((unsigned)fixed)+unknown<7)return true;
 }return false;}
void addEdge(int u,int v,int a){int i=E.size();E.push_back({u,v,a});idx[u][v].push_back(i);idx[v][u].push_back(i);}
void save(){vector<pair<int,int>>R;auto add=[&](int a,int b){if(a>b)swap(a,b);R.emplace_back(a,b);};
 for(int i=1;i<=8;i++)add(0,i);
 auto id=[](int g,int x){return 9+7*g+x;};
 for(int x=0;x<7;x++){add(1,id(0,x));add(2,id(0,x));for(int g=1;g<7;g++)add(g+2,id(g,x));}
 for(auto e:E){assert(e.a>=0);for(int x=0;x<7;x++)add(id(e.u,x),id(e.v,mod(x+e.a)));}
 sort(R.begin(),R.end());assert(R.size()==232&&adjacent_find(R.begin(),R.end())==R.end());uint64_t A[58]{};for(auto[u,v]:R){A[u]|=1ULL<<v;A[v]|=1ULL<<u;}
 for(int i=0;i<58;i++){assert(__builtin_popcountll(A[i])==8);uint64_t C=A[i]|1ULL<<i;for(auto q=A[i];q;q&=q-1)C|=A[__builtin_ctzll(q)];assert(C==((1ULL<<58)-1));}
 ofstream o("answer-voltage58.txt");o<<"58 "<<R.size()<<"\n";for(auto[u,v]:R)o<<u<<" "<<v<<"\n";cout<<"FOUND "<<nodes<<" complete "<<complete<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
bool dfs(){nodes++;if(prune()){pruned++;return false;}int e=-1,best=99,M=0;
 for(int i=0;i<(int)E.size();i++)if(E[i].a<0){int m=options(i,E[i].u);int n=__builtin_popcount((unsigned)m);if(n==0)return false;if(n<best){e=i;M=m;best=n;}}
 if(e<0){complete++;save();return true;}
 auto&x=E[e];for(int a=1;a<7;a++)if(M>>a&1){
  // parallel edges indistinguishable
  bool ok=true;for(int f:idx[x.u][x.v])if(f!=e&&E[f].a>=0&&((f<e&&E[f].a>a)||(f>e&&E[f].a<a)))ok=false;if(!ok)continue;
  x.a=a;used[x.u]|=1<<a;used[x.v]|=1<<mod(-a);
  if(dfs())return true;used[x.u]&=~(1<<a);used[x.v]&=~(1<<mod(-a));x.a=-1;
 }return false;}
int main(){for(int j=1;j<7;j++)addEdge(0,j,0);for(int i=1;i<7;i++)for(int j=i+1;j<7;j++)addEdge(i,j,-1);for(int i=1;i<7;i+=2)addEdge(i,i+1,-1);
 // Gauge h_0j=0. Multiplication by nonzero residue normalizes one
 // edge to ±1, but parallel-edge ordering must not exclude it; use a nonparallel edge.
 int e=idx[1][3][0];E[e].a=1;used[1]|=1<<1;used[3]|=1<<6;
 if(!dfs())cout<<"EXACT no graph in family nodes "<<nodes<<" pruned "<<pruned<<" complete "<<complete<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
