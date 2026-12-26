#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <unordered_set>
#include <chrono>
#include <random>
using namespace std;
using Mask=__uint128_t;
struct E{int s,t,l;Mask bit;};
struct Key {Mask used;int v;bool operator==(const Key&b)const{return used==b.used&&v==b.v;}};
static uint64_t mix(uint64_t x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Hash{size_t operator()(const Key&x)const{return mix((uint64_t)x.used)^mix((uint64_t)(x.used>>64))^mix((unsigned)x.v+0x9e3779b9);}};
int n,m,k,root,mode;long long budget,nodes=0,prunes=0,local=0,memhits=0;bool stopped=false;
vector<E> es;vector<vector<int>> adj,rev;vector<int> path,answer,fs,bs,qv;int tick=0;
vector<Mask> omask,imask;vector<int> tail,vis;vector<vector<int>> partner;unordered_set<Key,Hash> memo;
Mask ALL;
bool necessary(int v,Mask used){
 ++tick;qv.clear();qv.push_back(v);fs[v]=tick;
 for(size_t i=0;i<qv.size();++i)for(int e:adj[qv[i]]){auto&a=es[e];if((used&a.bit)||fs[a.t]==tick)continue;fs[a.t]=tick;qv.push_back(a.t);}
 if(fs[root]!=tick)return false;
 qv.clear();qv.push_back(root);bs[root]=tick;Mask labels=0;
 for(size_t i=0;i<qv.size();++i)for(int e:rev[qv[i]]){auto&a=es[e];if((used&a.bit)||fs[a.s]!=tick)continue;
  labels|=a.bit;if(bs[a.s]!=tick){bs[a.s]=tick;qv.push_back(a.s);}
 }
 return (labels|used)==ALL;
}
bool labelNecessary(int v,Mask used){
 Mask rem=ALL&~used;if(!rem)return v==root;
 if(adj[v].empty())return false;
 unsigned delta=es[adj[v][0]].l/k, seen=1U<<delta, front=seen, mask=(1U<<k)-1;
 Mask covered=0;
 while(front){
  unsigned u=__builtin_ctz(front);front&=front-1;
  Mask row=rem&(Mask(mask)<<(k*u)); covered|=row;
  unsigned add=((unsigned)(row>>(k*u)))&~seen;
  front|=add;seen|=add;
 }
 return covered==rem&&(seen&1U);
}
bool dfs(int v,Mask used,int d){
 if(++nodes>budget){stopped=true;return false;}
 if(used==ALL){if(v==root){answer=path;return true;}return false;}
 Key key{used,v};
 if(mode==1&&memo.count(key)){++memhits;return false;}
 if(mode==1&&(d%5==0||d>=k*k-5)&&!necessary(v,used)){++prunes;memo.insert(key);return false;}
 if(mode==2&&!labelNecessary(v,used)){++prunes;return false;}
 for(int i:adj[v]){const auto&e=es[i];if(used&e.bit)continue;
  Mask next=used|e.bit;
  if(next!=ALL&&!(omask[e.t]&~next)){++local;continue;}
  if(next==ALL&&e.t!=root){++local;continue;}
  path.push_back(i);if(dfs(e.t,next,d+1))return true;path.pop_back();if(stopped)return false;
 }
 if(mode==1)memo.insert(key);
 return false;
}
bool bi(int front,int back,Mask used,int depth){
 if(++nodes>budget){stopped=true;return false;}
 if(used==ALL){
  if(front!=back)return false;
  answer=path;answer.insert(answer.end(),tail.rbegin(),tail.rend());return true;
 }
 int nf=0,nb=0;
 for(int i:adj[front])if(!(used&es[i].bit))++nf;
 for(int i:rev[back])if(!(used&es[i].bit))++nb;
 if(!nf||!nb){++prunes;return false;}
 bool forward=nf<=nb;
 if(forward){
  for(int i:adj[front]){const auto&e=es[i];if(used&e.bit)continue;Mask next=used|e.bit;
   if(next!=ALL&&(!(omask[e.t]&~next)||!(imask[back]&~next))){++local;continue;}
   if(next==ALL&&e.t!=back){++local;continue;}
   path.push_back(i);if(bi(e.t,back,next,depth+1))return true;path.pop_back();if(stopped)return false;
  }
 }else{
  for(int i:rev[back]){const auto&e=es[i];if(used&e.bit)continue;Mask next=used|e.bit;
   if(next!=ALL&&(!(omask[front]&~next)||!(imask[e.s]&~next))){++local;continue;}
   if(next==ALL&&e.s!=front){++local;continue;}
   tail.push_back(i);if(bi(front,e.s,next,depth+1))return true;tail.pop_back();if(stopped)return false;
  }
 }
 return false;
}
bool touching(int v){for(int u:partner[v])if(vis[u])return true;return false;}
bool biContact(int front,int back,Mask used,int depth,bool hit){
 if(++nodes>budget){stopped=true;return false;}
 if(used==ALL){
  if(front!=back||!hit)return false;
  answer=path;answer.insert(answer.end(),tail.rbegin(),tail.rend());return true;
 }
 int nf=0,nb=0;
 for(int i:adj[front])if(!(used&es[i].bit))++nf;
 for(int i:rev[back])if(!(used&es[i].bit))++nb;
 if(!nf||!nb){++prunes;return false;}
 bool forward=nf<=nb;
 auto&choices=forward?adj[front]:rev[back];
 // If not yet matched, explore newly completing a uniform contact first.
 for(int pass=0;pass<(hit?1:2);++pass)for(int i:choices){
  const auto&e=es[i];if(used&e.bit)continue;Mask next=used|e.bit;
  int x=forward?e.t:e.s;
  bool h=hit||touching(x);
  if(!hit&&h!=(pass==0))continue;
  int f=forward?x:front,b=forward?back:x;
  if(next!=ALL&&(!(omask[f]&~next)||!(imask[b]&~next))){++local;continue;}
  if(next==ALL&&(f!=b||!h)){++local;continue;}
  ++vis[x];if(forward)path.push_back(i);else tail.push_back(i);
  if(biContact(f,b,next,depth+1,h))return true;
  if(forward)path.pop_back();else tail.pop_back();--vis[x];
  if(stopped)return false;
 }
 return false;
}
int main(int argc,char**argv){
 mode=argc>1?atoi(argv[1]):0;budget=argc>2?atoll(argv[2]):1000000;unsigned seed=argc>3?atoi(argv[3]):0;
 cin>>k>>n>>m>>root;if(k*k>128)return 2;ALL=k*k==128?~Mask(0):(Mask(1)<<(k*k))-Mask(1);
 adj.resize(n);rev.resize(n);fs.resize(n);bs.resize(n);omask.resize(n);imask.resize(n);
 int start=-1;
 for(int i=0;i<m;++i){E e;cin>>e.s>>e.t>>e.l;if(e.l<0||e.l>=k*k)return 2;e.bit=Mask(1)<<e.l;es.push_back(e);
  adj[e.s].push_back(i);rev[e.t].push_back(i);omask[e.s]|=e.bit;imask[e.t]|=e.bit;
  if(e.s==root&&e.l==0){if(start!=-1)return 2;start=i;}
 }
 if(mode==4){int p;cin>>p;partner.resize(n);vis.resize(n);for(int i=0;i<p;++i){int a,b;cin>>a>>b;partner[a].push_back(b);partner[b].push_back(a);}}
 if(start<0){cout<<"UNSAT 0 0 0 0 0 0\n\n";return 0;}
 if(seed){mt19937 rng(seed);for(auto&e:adj)shuffle(e.begin(),e.end(),rng);for(auto&e:rev)shuffle(e.begin(),e.end(),rng);}
 auto t0=chrono::steady_clock::now();
 path.push_back(start);bool ok;
 if(mode==4){vis[root]++;bool hit=touching(es[start].t);vis[es[start].t]++;ok=biContact(es[start].t,root,Mask(1),1,hit);}
 else ok=mode==3?bi(es[start].t,root,Mask(1),1):dfs(es[start].t,Mask(1),1);
 double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
 cout<<(ok?"FOUND":stopped?"CAPPED":"UNSAT")<<" "<<nodes<<" "<<local<<" "<<prunes<<" "<<memhits<<" "<<memo.size()<<" "<<sec<<"\n";
 for(int e:answer)cout<<e<<" ";cout<<"\n";
}
