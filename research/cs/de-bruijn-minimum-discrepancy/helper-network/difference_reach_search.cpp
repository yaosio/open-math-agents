#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <queue>
#include <unordered_set>
#include <chrono>
using namespace std;
struct E{int s,t,l;uint64_t bit;};
int n,m,k,root,mode;long long budget,nodes=0,prunes=0,memhits=0;bool stopped=false;
vector<E> es;vector<vector<int>> adj,rev;vector<int> path,answer,fs,bs,queuev;int tick=0;
unordered_set<uint64_t> memo;
uint64_t ALL;
bool necessary(int v,uint64_t used){
 ++tick;queuev.clear();queuev.push_back(v);fs[v]=tick;
 for(size_t i=0;i<queuev.size();++i)for(int e:adj[queuev[i]]){auto &a=es[e];if((used&a.bit)||fs[a.t]==tick)continue;fs[a.t]=tick;queuev.push_back(a.t);}
 if(fs[root]!=tick)return false;
 queuev.clear();queuev.push_back(root);bs[root]=tick;
 uint64_t labels=0;
 for(size_t i=0;i<queuev.size();++i)for(int e:rev[queuev[i]]){auto &a=es[e];if((used&a.bit)||fs[a.s]!=tick)continue;labels|=a.bit;if(bs[a.s]!=tick){bs[a.s]=tick;queuev.push_back(a.s);}}
 return (labels|used)==ALL;
}
bool dfs(int v,uint64_t used,int d){
 if(++nodes>budget){stopped=true;return false;}
 if(used==ALL){if(v==root){answer=path;return true;}return false;}
 uint64_t key=(used<<16)|(uint64_t)v;
 if(mode&&memo.count(key)){++memhits;return false;}
 if(mode&&(d%3==0||d>=k*k-6)&&!necessary(v,used)){++prunes;memo.insert(key);return false;}
 for(int i:adj[v]){const auto &e=es[i];if(used&e.bit)continue;path.push_back(i);if(dfs(e.t,used|e.bit,d+1))return true;path.pop_back();if(stopped)return false;}
 if(mode)memo.insert(key);return false;
}
int main(int argc,char**argv){mode=argc>1?atoi(argv[1]):1;budget=argc>2?atoll(argv[2]):1000000;cin>>k>>n>>m>>root;ALL=(1ull<<(k*k))-1;adj.resize(n);rev.resize(n);fs.resize(n);bs.resize(n);for(int i=0;i<m;++i){E e;cin>>e.s>>e.t>>e.l;e.bit=1ull<<e.l;es.push_back(e);adj[e.s].push_back(i);rev[e.t].push_back(i);}
 auto t0=chrono::steady_clock::now();bool ok=dfs(root,0,0);double sec=chrono::duration<double>(chrono::steady_clock::now()-t0).count();cout<<(ok?"FOUND":stopped?"CAPPED":"UNSAT")<<" "<<nodes<<" "<<prunes<<" "<<memhits<<" "<<memo.size()<<" "<<sec<<"\n";for(int e:answer)cout<<e<<" ";cout<<"\n";}
