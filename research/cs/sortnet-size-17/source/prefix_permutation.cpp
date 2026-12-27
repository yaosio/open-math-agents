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

// Permute every wire in a prefix, keeping the suffix unchanged.
// For permutations preserving the direction of every prefix comparator,
// reachable states and their raw multiplicities are exactly permuted.
int main(int argc,char**argv){
 if(argc<2)return 2;for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){ids[i][j]=gs.size();gs.push_back({i,j,1<<i,1<<j,(1<<i)|(1<<j)});}
 ifstream f(argv[1]);vector<int>n;int i,j;while(f>>i>>j)n.push_back(ids[i][j]);
 vector<array<int,N>> ps;
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){array<int,N>p;iota(p.begin(),p.end(),0);swap(p[i],p[j]);ps.push_back(p);}
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++)for(int rev=0;rev<2;rev++){array<int,N>p;iota(p.begin(),p.end(),0);if(!rev){p[i]=j;p[j]=k;p[k]=i;}else{p[i]=k;p[j]=i;p[k]=j;}ps.push_back(p);}
 vector<vector<pair<int,int>>> moved(ps.size());for(int k=0;k<(int)ps.size();k++)for(int i=0;i<N;i++)if(ps[k][i]!=i)moved[k].push_back({1<<i,1<<ps[k][i]});
 vector<int>v(S),nr(S),cr(S,1),alive(ps.size(),1);iota(v.begin(),v.end(),0);vector<int>w(S,1);auto g=suffix(n);int best=current(g[0],w).r;long long trials=0,ruled=0;auto t=chrono::steady_clock::now();
 cout<<"initial bad="<<best<<"\n";
 for(int p=1;p<=(int)n.size();p++){
  auto gate=gs[n[p-1]];vector<int>next;for(int x:v){int y=app(x,n[p-1]);if(!nr[y])next.push_back(y);nr[y]+=cr[x];cr[x]=0;}swap(cr,nr);v.swap(next);
  for(int k=0;k<(int)ps.size();k++){
   if(alive[k]&&ps[k][gate.i]>ps[k][gate.j]){alive[k]=0;ruled++;}
   if(!alive[k])continue;
   trials++;int fail=0;
   for(int x:v){int y=x;for(auto [a,b]:moved[k])if(x&a)y^=a^b;if(!g[p][y]){fail+=cr[x];if(fail>=best)break;}}
   if(fail<best){auto c=n;for(int z=0;z<p;z++){auto a=gs[c[z]];c[z]=ids[ps[k][a.i]][ps[k][a.j]];}assert(current(suffix(c)[0],w).r==fail);best=fail;save(c,"experiments/prefix-perm-best-"+to_string(best)+".txt");cout<<"BEST "<<best<<" prefix="<<p<<" permutation="<<k<<"\n"<<flush;if(!best)return 0;}
  }
 }
 cout<<"trials="<<trials<<" excluded permutations="<<ruled<<" best="<<best<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
