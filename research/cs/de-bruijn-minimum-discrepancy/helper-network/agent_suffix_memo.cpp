#include <algorithm>
#include <iostream>
#include <vector>
#include <chrono>
#include <random>
#include <cstdint>
#include <unordered_set>
using namespace std;
using Mask=__uint128_t;
struct E{int s,t,l,v;Mask bit;};
struct Key {Mask U;int f,b;bool operator==(const Key&o)const{return U==o.U&&f==o.f&&b==o.b;}};
uint64_t mix64(uint64_t x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Hash{size_t operator()(const Key&x)const{return mix64((uint64_t)x.U)^mix64((uint64_t)(x.U>>64))^mix64(((uint64_t)(unsigned)x.f<<32)|(unsigned)x.b);}};
unordered_set<Key,Hash> memo;long long hits=0;int memoDepth=20;
int n,m,k,anchor,rootp,target,targetp,zcount;long long cap,nodes=0,local=0,prunes=0;bool stopped=false;
vector<E> es;vector<vector<int>> adj,rev;vector<Mask> omask,imask;vector<int> path,tail,answer;
Mask ALL;
int mod(int x){return x<0?x+k:x>=k?x-k:x;}
bool dfs(int f,int b,Mask used,int rem){
 if(++nodes>cap){stopped=true;return false;}
 if(used==ALL){
  if(f!=b)return false;
  answer=path;answer.insert(answer.end(),tail.rbegin(),tail.rend());return true;
 }
 bool cache=rem<=memoDepth;Key key{used,f,b};
 if(cache&&memo.count(key)){++hits;return false;}
 int nf=0,nb=0;for(int i:adj[f])if(!(used&es[i].bit))++nf;for(int i:rev[b])if(!(used&es[i].bit))++nb;
 if(!nf||!nb){++prunes;if(cache&&memo.size()<2000000)memo.insert(key);return false;}
 bool forward=nf<=nb;auto&choices=forward?adj[f]:rev[b];
 for(int i:choices){
  auto&e=es[i];if(used&e.bit)continue;Mask next=used|e.bit;
  int x=forward?e.t:e.s;
  int F=forward?x:f,B=forward?b:x;
  if(next!=ALL&&(!(omask[F]&~next)||!(imask[B]&~next))){++local;continue;}
  if(next==ALL&&F!=B){++local;continue;}
  if(forward)path.push_back(i);else tail.push_back(i);
  if(dfs(F,B,next,rem-1))return true;
  if(forward)path.pop_back();else tail.pop_back();if(stopped)return false;
 }
 if(cache&&memo.size()<2000000)memo.insert(key);return false;
}
int main(int argc,char**argv){
 cap=argc>1?atoll(argv[1]):10000000;unsigned seed=argc>2?atoi(argv[2]):0;memoDepth=argc>3?atoi(argv[3]):20;
 cin>>k>>n>>m>>anchor>>rootp>>target>>targetp>>zcount;
 if(k*k>128)return 2;ALL=k*k==128?~Mask(0):(Mask(1)<<(k*k))-1;
 adj.resize(n);rev.resize(n);omask.resize(n);imask.resize(n);
 for(int i=0;i<m;++i){E e;cin>>e.s>>e.t>>e.l>>e.v;e.bit=Mask(1)<<e.l;es.push_back(e);adj[e.s].push_back(i);rev[e.t].push_back(i);omask[e.s]|=e.bit;imask[e.t]|=e.bit;}
 Mask used=1;for(int i=0;i<zcount;++i){int l;cin>>l;Mask b=Mask(1)<<l;if(used&b)return 2;used|=b;}
 if(seed){mt19937 rng(seed);for(auto&e:adj)shuffle(e.begin(),e.end(),rng);for(auto&e:rev)shuffle(e.begin(),e.end(),rng);}
 auto t0=chrono::steady_clock::now();path.push_back(anchor);auto&e=es[anchor];int p=mod(rootp+e.v);
 bool ok=dfs(e.t,target,used,k*k-zcount-1);
 double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 cout<<(ok?"FOUND":stopped?"CAPPED":"UNSAT")<<" "<<nodes<<" "<<local<<" "<<prunes<<" "<<hits<<" "<<memo.size()<<" "<<sec<<"\n";
 for(int i:answer)cout<<i<<" ";cout<<"\n";
}
