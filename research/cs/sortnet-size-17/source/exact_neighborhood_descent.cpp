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
int main(int argc,char**argv){
 if(argc<5){cerr<<"usage seed deletion steps seed_random [restart]\n";return 2;}for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){ids[i][j]=gs.size();gs.push_back({i,j,1<<i,1<<j,(1<<i)|(1<<j)});}
 ifstream f(argv[1]);vector<int>net;int i,j;while(f>>i>>j)net.push_back(ids[i][j]);int deletion=atoi(argv[2]);if(deletion>=0)net.erase(net.begin()+deletion);int steps=atoi(argv[3]);unsigned sd=atoi(argv[4]);mt19937 rng(sd);
 vector<int>w(S,1),bestnet=net;auto g=suffix(net);Sc now=current(g[0],w);int best=now.r;vector<vector<int>>tabu(net.size(),vector<int>(G,0));auto start=chrono::steady_clock::now();int stall=0;
 cout<<"initial bad="<<best<<" gates="<<net.size()<<"\n"<<flush;
 for(int it=1;it<=steps;it++){
  auto moves=scores(net,w,g,now);
  long long score=LLONG_MAX;vector<int>opts;int minraw=999999;
  for(int k=0;k<(int)moves.size();k++){auto &m=moves[k];minraw=min(minraw,m.s.r);if(tabu[m.p][m.c]>it&&m.s.r>=best)continue;if(m.s.w<score){score=m.s.w;opts.clear();}if(m.s.w==score)opts.push_back(k);}
  if(it==1)cout<<"exact single move minimum raw="<<minraw<<" options="<<moves.size()<<"\n"<<flush;
  // Increase penalties on genuinely failed inputs at a weighted local minimum.
  if(!opts.size()||score>=now.w){for(int x=0;x<S;x++)if(!g[0][x])w[x]+=1;now=current(g[0],w);stall++;continue;}
  auto m=moves[opts[rng()%opts.size()]];int old=net[m.p];net[m.p]=m.c;tabu[m.p][old]=it+5+rng()%11;
  g=suffix(net);now=current(g[0],w);assert(now.r==m.s.r&&now.w==m.s.w);
  if(now.r<best){best=now.r;bestnet=net;stall=0;save(net,"experiments/near-best-"+to_string(best)+"-seed"+to_string(sd)+".txt");cout<<"BEST "<<best<<" it="<<it<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n"<<flush;}
  if(!best){save(net,"certificates/found-exact-neighborhood.txt");return 0;}
  if(it%25==0)cout<<"it="<<it<<" raw="<<now.r<<" best="<<best<<" weighted="<<now.w<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n"<<flush;
  if(stall>100){net=bestnet;for(int z=0;z<2;z++){unsigned p=rng()%net.size();net[p]=rng()%G;}g=suffix(net);now=current(g[0],w);stall=0;}
 }
 cout<<"final best="<<best<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
