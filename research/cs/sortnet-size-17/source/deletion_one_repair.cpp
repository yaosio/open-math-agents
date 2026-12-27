// Exact entire-network deletion + one gate replacement, using constrained suffix acceptance.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int N=17,S=1<<N,ALL=S-1,G=136;
struct Gate{int i,j,lo,hi,dx;};vector<Gate> gs;
int app(int x,int c){auto g=gs[c];return (x&g.lo)&&!(x&g.hi)?x^g.dx:x;}
bool sorted_state(int x){return !x || (x|(x-1))==ALL;}
int id(int i,int j){for(int k=0;k<G;k++)if(gs[k].i==i&&gs[k].j==j)return k;abort();}
struct M{uint64_t a[3];};M full(){return{{~0ull,~0ull,255}};}bool empty(M a){return !(a.a[0]|a.a[1]|a.a[2]);}
void build(vector<int>const&net,vector<vector<int>>&p,vector<vector<uint8_t>>&g){
 int l=net.size();p.resize(l+1);p[0].resize(S);iota(p[0].begin(),p[0].end(),0);for(int k=0;k<l;k++){auto v=p[k];for(int&x:v)x=app(x,net[k]);sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());p[k+1]=move(v);}
 g.assign(l+1,vector<uint8_t>(S));for(int x=0;x<S;x++)g[l][x]=sorted_state(x);for(int k=l-1;k>=0;k--)for(int x=0;x<S;x++)g[k][x]=g[k+1][app(x,net[k])];
}
int narrow(M &m,int x,vector<uint8_t>const&good){
 int checked=0;
 for(int q=0;q<3;q++){uint64_t bits=m.a[q];while(bits){int z=__builtin_ctzll(bits);bits&=bits-1;int c=64*q+z;checked++;if(!good[app(x,c)])m.a[q]&=~(1ull<<z);}}
 return checked;
}
bool verify(vector<int>const&net){for(int x=0;x<S;x++){int y=x;for(int c:net)y=app(y,c);if(!sorted_state(y))return false;}return true;}
int main(int argc,char**argv){
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)gs.push_back({i,j,1<<i,1<<j,(1<<i)|(1<<j)});
 if(argc!=2)return 2;vector<int>old;ifstream f(argv[1]);int i,j;while(f>>i>>j)old.push_back(id(i,j));assert(verify(old));long long trials=0,checks=0,invalid=0,exact=0;auto start=chrono::steady_clock::now();
 for(int d=0;d<(int)old.size();d++){
  auto net=old;net.erase(net.begin()+d);vector<vector<int>>p;vector<vector<uint8_t>>g;build(net,p,g);
  int b=count(g[0].begin(),g[0].end(),0);if(!b){cerr<<"single deletion works\n";return 3;}
  long long local=0,ls=0;
  for(int k=0;k<(int)net.size();k++){
   M m=full();const auto &good=g[k+1];const auto &v=p[k];
   // Failures of the unmodified gate are obligatory constraints; process them first.
   for(int x:v)if(!good[app(x,net[k])]){checks+=narrow(m,x,good);if(empty(m))break;}
   if(!empty(m))
    for(int x:v)if(good[app(x,net[k])]){checks+=narrow(m,x,good);if(empty(m))break;}
   trials++;local++;
   if(empty(m)){invalid++;continue;}
   for(int q=0;q<3;q++)if(m.a[q]){int c=64*q+__builtin_ctzll(m.a[q]);auto candidate=net;candidate[k]=c;assert(verify(candidate));ofstream out("certificates/found-deletion-one-repair.txt");out<<"sort 17\n";for(int a:candidate)out<<gs[a].i<<" "<<gs[a].j<<"\n";cout<<"FOUND deletion="<<d<<" repair="<<k<<" "<<gs[c].i<<" "<<gs[c].j<<"\n";return 0;}
  }
  auto elapsed=chrono::duration<double>(chrono::steady_clock::now()-start).count();
  cout<<"deleted="<<d<<" unsorted="<<b<<" exact positions="<<local<<" cumulative="<<trials<<" action checks="<<checks<<" time="<<elapsed<<"\n"<<flush;
 }
 cout<<"NO exact all "<<trials<<" replacement placements with "<<checks<<" action checks\n";
}
