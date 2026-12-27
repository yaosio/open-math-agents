// Independent audit using raw input counterexamples and exact direct suffix replay (no prefix sets or suffix tables).
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;constexpr int N=17,S=1<<N,ALL=S-1;
struct G{int i,j;};vector<G> read(const char*p){ifstream f(p);vector<G>v;int a,b;while(f>>a>>b)v.push_back({a,b});return v;}
int step(int x,G g){int b=(x>>g.i)&1,c=(x>>g.j)&1;return (b&&!c)? x-(1<<g.i)+(1<<g.j):x;}
bool sorted(int x){return x==0||(x|(x-1))==ALL;}
int eval(int x,vector<G>const&net,int from=0){for(int k=from;k<(int)net.size();k++)x=step(x,net[k]);return x;}
int main(int argc,char**argv){assert(argc==2);auto seed=read(argv[1]);for(int x=0;x<S;x++)assert(sorted(eval(x,seed)));long long count=0,probes=0,full=0;auto start=chrono::steady_clock::now();
 for(int d=0;d<(int)seed.size();d++){
  auto net=seed;net.erase(net.begin()+d);vector<int>bad;
  for(int x=0;x<S;x++)if(!sorted(eval(x,net)))bad.push_back(x);
  assert(!bad.empty());
  vector<vector<int>>states(net.size(),vector<int>(bad.size()));for(int k=0;k<(int)bad.size();k++){int p=bad[k];for(int j=0;j<(int)net.size();j++){states[j][k]=p;p=step(p,net[j]);}}
  for(int j=0;j<(int)net.size();j++)for(int i=0;i<N;i++)for(int l=i+1;l<N;l++){
   bool fail=false;for(int x:states[j]){probes++;if(!sorted(eval(step(x,{i,l}),net,j+1))){fail=true;break;}}
   if(!fail){auto cand=net;cand[j]={i,l};full++;for(int x=0;x<S;x++)if(!sorted(eval(x,cand))){fail=true;break;}assert(fail);}
   count++;
  }
  if(d%10==0)cout<<"d="<<d<<" witnessed "<<bad.size()<<" total="<<count<<" full="<<full<<"\n"<<flush;
 }
 cout<<"PASS "<<count<<" exact deletion/replacement combinations, "<<probes<<" witness replays, "<<full<<" full verifications, "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" seconds\n";}
