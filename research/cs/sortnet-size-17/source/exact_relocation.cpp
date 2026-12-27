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
 for(int p=0;p<=(int)net.size();p++){
  auto &ok=g[p];int br=0;long long bw=0;array<int,G>dr{};array<long long,G>dw{};
  for(int x:v){bool bad=!ok[x];if(bad){br+=cr[x];bw+=cw[x];}
   unsigned ones=x,zero=(~x)&ALL;while(ones){int i=__builtin_ctz(ones);ones&=ones-1;unsigned z=zero&(~0u<<(i+1));while(z){int j=__builtin_ctz(z);z&=z-1;int y=x^(1<<i)^(1<<j);if(ok[y]!=ok[x]){int c=ids[i][j],sgn=bad?-1:1;dr[c]+=sgn*cr[x];dw[c]+=sgn*cw[x];}}}
  }
  assert(br==now.r&&bw==now.w);
  for(int c=0;c<G;c++)out.push_back({p,c,{br+dr[c],bw+dw[c]}});
  if(p==(int)net.size())break;vector<int>next;next.reserve(v.size());for(int x:v){int y=app(x,net[p]);if(!nr[y])next.push_back(y);nr[y]+=cr[x];nw[y]+=cw[x];cr[x]=0;cw[x]=0;}
  swap(cr,nr);swap(cw,nw);v.swap(next);
 }
 return out;
}
void save(vector<int>const&net,string name){ofstream f(name);f<<"sort 17\n";for(int c:net)f<<gs[c].i<<" "<<gs[c].j<<"\n";}

int main(int argc,char**argv){
 if(argc!=2)return 2;
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){ids[i][j]=gs.size();gs.push_back({i,j,1<<i,1<<j,(1<<i)|(1<<j)});}
 ifstream f(argv[1]);vector<int>old;int i,j;while(f>>i>>j)old.push_back(ids[i][j]);
 vector<int>w(S,1);int best=current(suffix(old)[0],w).r;long long cases=0;auto t=chrono::steady_clock::now();
 cout<<"initial bad="<<best<<"\n";
 for(int d=0;d<(int)old.size();d++){
  auto net=old;net.erase(net.begin()+d);auto g=suffix(net);auto moves=scores(net,w,g,current(g[0],w));cases+=moves.size();
  for(auto m:moves)if(m.s.r<best){
   auto c=net;c.insert(c.begin()+m.p,m.c);assert(current(suffix(c)[0],w).r==m.s.r);
   best=m.s.r;save(c,"experiments/relocate-best-"+to_string(best)+".txt");cout<<"BEST "<<best<<" deletion="<<d<<" insertion="<<m.p<<" gate="<<gs[m.c].i<<","<<gs[m.c].j<<"\n"<<flush;
  }
 }
 cout<<"cases="<<cases<<" best="<<best<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
