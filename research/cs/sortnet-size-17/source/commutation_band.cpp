// All 70*136 single comparator replacements scored exactly by weighted reachable-state counts.
#include <algorithm>
#include <climits>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
#include <queue>
#include <unordered_set>
#include <deque>
using namespace std;constexpr int N=17,S=1<<N,ALL=S-1,G=136;
struct Gate{int i,j,lo,hi,dx;};vector<Gate>gs;int ids[N][N];
int app(int x,int c){auto &g=gs[c];return (x&g.lo)&&!(x&g.hi)?x^g.dx:x;}
bool sorted_state(int x){return !x||(x|(x-1))==ALL;}
struct Sc{int r;long long w;};
struct Move{int p,c;Sc s;};
vector<vector<uint8_t>> suffix(vector<int>const&net){int l=net.size();vector<vector<uint8_t>>g(l+1,vector<uint8_t>(S));for(int x=0;x<S;x++)g[l][x]=sorted_state(x);for(int k=l-1;k>=0;k--)for(int x=0;x<S;x++)g[k][x]=g[k+1][app(x,net[k])];return g;}
Sc current(vector<uint8_t>const&g,vector<int>const&weight){Sc s{0,0};for(int x=0;x<S;x++)if(!g[x]){s.r++;s.w+=weight[x];}return s;}
vector<Move> scores(vector<int>const&net,vector<int>const&weights,vector<vector<uint8_t>>const&g,Sc now){
 vector<int> v(S),nr(S),cr(S,1);iota(v.begin(),v.end(),0);vector<long long>cw(weights.begin(),weights.end()),nw(S);
 vector<Move>out;out.reserve(net.size()*G);
 for(int p=0;p<(int)net.size();p++){
  auto &ok=g[p+1];int br=0;long long bw=0;array<int,G>dr{};array<long long,G>dw{};
  for(int x:v){bool bad=!ok[x];if(bad){br+=cr[x];bw+=cw[x];}
   unsigned ones=x,zero=(~x)&ALL;while(ones){int i=__builtin_ctz(ones);ones&=ones-1;unsigned z=zero&(~0u<<(i+1));while(z){int j=__builtin_ctz(z);z&=z-1;int y=x^(1<<i)^(1<<j);if(ok[y]!=ok[x]){int c=ids[i][j],sgn=bad?-1:1;dr[c]+=sgn*cr[x];dw[c]+=sgn*cw[x];}}}
  }
  assert(br+dr[net[p]]==now.r&&bw+dw[net[p]]==now.w);
  for(int c=0;c<G;c++)if(c!=net[p])out.push_back({p,c,{br+dr[c],bw+dw[c]}});
  vector<int>next;next.reserve(v.size());for(int x:v){int y=app(x,net[p]);if(!nr[y])next.push_back(y);nr[y]+=cr[x];nw[y]+=cw[x];cr[x]=0;cw[x]=0;}
  swap(cr,nr);swap(cw,nw);v.swap(next);
 }
 return out;
}
void save(vector<int>const&net,string name){ofstream f(name);f<<"sort 17\n";for(int c:net)f<<gs[c].i<<" "<<gs[c].j<<"\n";}

// Lexicographically smallest topological order for the dependence poset of gates:
// the relative order of gates sharing a wire cannot change; disjoint ones commute.
vector<int> canon(vector<int> n){
 int l=n.size();vector<int> indeg(l);vector<vector<int>> out(l);int last[N];fill(last,last+N,-1);
 for(int k=0;k<l;k++){auto g=gs[n[k]];int a=last[g.i],b=last[g.j];if(a>=0){out[a].push_back(k);indeg[k]++;}if(b>=0&&a!=b){out[b].push_back(k);indeg[k]++;}last[g.i]=last[g.j]=k;}
 priority_queue<pair<int,int>,vector<pair<int,int>>,greater<pair<int,int>>> q;for(int k=0;k<l;k++)if(!indeg[k])q.push({n[k],k});
 vector<int> r;while(q.size()){auto [c,i]=q.top();q.pop();r.push_back(c);for(int j:out[i])if(!--indeg[j])q.push({n[j],j});}assert(r.size()==n.size());return r;
}
string key(vector<int>const&n){string k;for(int c:n)k.push_back((char)c);return k;}
int main(int argc,char**argv){
 if(argc<4)return 2;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){ids[i][j]=gs.size();gs.push_back({i,j,1<<i,1<<j,(1<<i)|(1<<j)});}
 ifstream f(argv[1]);vector<int>seed;int i,j;while(f>>i>>j)seed.push_back(ids[i][j]);int cap=atoi(argv[2]);mt19937 rng(atoi(argv[3]));
 vector<int>w(S,1);auto initial=current(suffix(seed)[0],w).r;deque<vector<int>> todo;unordered_set<string> seen;auto c=canon(seed);todo.push_back(c);seen.insert(key(c));int processed=0,best=initial;int threshold=argc>4?atoi(argv[4]):initial;long long admitted=0,duplicates=0;auto t=chrono::steady_clock::now();
 while(!todo.empty()&&processed<cap){
  auto n=move(todo.front());todo.pop_front();auto g=suffix(n);auto now=current(g[0],w);assert(now.r<=threshold);auto moves=scores(n,w,g,now);shuffle(moves.begin(),moves.end(),rng);
  for(auto m:moves)if(m.s.r<=threshold){auto v=n;v[m.p]=m.c;v=canon(v);auto k=key(v);if(!seen.insert(k).second){duplicates++;continue;}admitted++;if(m.s.r<best){best=m.s.r;assert(current(suffix(v)[0],w).r==best);save(v,"experiments/band-best-"+to_string(best)+".txt");cout<<"BEST "<<best<<" processed="<<processed<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n"<<flush;if(!best)return 0;}todo.push_back(move(v));}
  processed++;if(processed%25==0){cout<<"processed="<<processed<<" queued="<<todo.size()<<" unique="<<seen.size()<<" duplicates="<<duplicates<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n"<<flush;}
  if(processed%10==0||processed==1)save(n,"experiments/band-sample-"+to_string(processed)+".txt");
 }
 cout<<"final processed="<<processed<<" queued="<<todo.size()<<" unique="<<seen.size()<<" best="<<best<<"\n";
}
