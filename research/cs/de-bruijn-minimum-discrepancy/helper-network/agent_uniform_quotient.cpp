#include <algorithm>
#include <iostream>
#include <vector>
#include <chrono>
#include <random>
#include <cstdint>
using namespace std;
using Mask=__uint128_t;
struct E{int s,t,l,v;Mask bit;};
int n,m,k,root,rootp;long long cap,nodes=0,local=0,prunes=0;bool stopped=false;
vector<E> es;vector<vector<int>> adj,rev;vector<Mask> omask,imask;vector<int> path,tail,answer,vis;
Mask ALL;
int mod(int x){return x<0?x+k:x>=k?x-k:x;}
bool touching(int x,int p){return vis[x*k+mod(p+1)]||vis[x*k+mod(p-1)];}
bool dfs(int f,int fp,int b,int bp,Mask used,bool hit){
 if(++nodes>cap){stopped=true;return false;}
 if(used==ALL){
  if(f!=b||fp!=bp||!hit)return false;
  answer=path;answer.insert(answer.end(),tail.rbegin(),tail.rend());return true;
 }
 int nf=0,nb=0;for(int i:adj[f])if(!(used&es[i].bit))++nf;for(int i:rev[b])if(!(used&es[i].bit))++nb;
 if(!nf||!nb){++prunes;return false;}
 bool forward=nf<=nb;auto&choices=forward?adj[f]:rev[b];
 for(int pass=0;pass<(hit?1:2);++pass)for(int i:choices){
  auto&e=es[i];if(used&e.bit)continue;Mask next=used|e.bit;
  int x=forward?e.t:e.s,p=forward?mod(fp+e.v):mod(bp-e.v);
  bool h=hit||touching(x,p);if(!hit&&h!=(pass==0))continue;
  int F=forward?x:f,B=forward?b:x,FP=forward?p:fp,BP=forward?bp:p;
  if(next!=ALL&&(!(omask[F]&~next)||!(imask[B]&~next))){++local;continue;}
  if(next==ALL&&(F!=B||FP!=BP||!h)){++local;continue;}
  ++vis[x*k+p];if(forward)path.push_back(i);else tail.push_back(i);
  if(dfs(F,FP,B,BP,next,h))return true;
  if(forward)path.pop_back();else tail.pop_back();--vis[x*k+p];if(stopped)return false;
 }
 return false;
}
int main(int argc,char**argv){
 cap=argc>1?atoll(argv[1]):10000000;unsigned seed=argc>2?atoi(argv[2]):0;
 cin>>k>>n>>m>>root>>rootp;ALL=(Mask(1)<<(k*k))-1;adj.resize(n);rev.resize(n);omask.resize(n);imask.resize(n);vis.resize(n*k);int start=-1;
 for(int i=0;i<m;++i){E e;cin>>e.s>>e.t>>e.l>>e.v;e.bit=Mask(1)<<e.l;es.push_back(e);adj[e.s].push_back(i);rev[e.t].push_back(i);omask[e.s]|=e.bit;imask[e.t]|=e.bit;if(e.s==root&&e.l==0){if(start!=-1)return 2;start=i;}}
 if(start<0){cout<<"UNSAT 0 0 0 0\n\n";return 0;}
 if(seed){mt19937 rng(seed);for(auto&e:adj)shuffle(e.begin(),e.end(),rng);for(auto&e:rev)shuffle(e.begin(),e.end(),rng);}
 auto t0=chrono::steady_clock::now();path.push_back(start);auto&e=es[start];int p=mod(rootp+e.v);
 vis[root*k+rootp]++;bool hit=touching(e.t,p);vis[e.t*k+p]++;
 bool ok=dfs(e.t,p,root,rootp,1,hit);
 double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 cout<<(ok?"FOUND":stopped?"CAPPED":"UNSAT")<<" "<<nodes<<" "<<local<<" "<<prunes<<" "<<sec<<"\n";
 for(int i:answer)cout<<i<<" ";cout<<"\n"; 
}
