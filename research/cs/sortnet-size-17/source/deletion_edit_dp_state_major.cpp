// Exact dynamic witness-guided fixed-length edit search. The single-input suffix DP uses bitset preimages.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int N=17,S=1<<N,NW=S/64,G=136,ALL=S-1;
using Bits=array<uint64_t,NW>;
struct Gate{int i,j,lo,hi,dx;Bits inv,pair;};vector<Gate> gs;
array<Bits,N> pats;
bool has(Bits const&a,int x){return a[x>>6]>>(x&63)&1;}
bool sorted_state(int x){return !x||(x|(x-1))==ALL;}
int app(int x,int c){auto &g=gs[c];return (x&g.lo)&&!(x&g.hi)?x^g.dx:x;}
int gid(int i,int j){for(int k=0;k<G;k++)if(gs[k].i==i&&gs[k].j==j)return k;abort();}
struct Mask{uint64_t a[3];};Mask full(){return{{~0ull,~0ull,255}};}bool empty(Mask a){return !(a.a[0]|a.a[1]|a.a[2]);}void reduce(Mask&a,Mask b){for(int i=0;i<3;i++)a.a[i]&=b.a[i];}
void shift_or(Bits &out,Bits const&in,Gate const&g){
 int d=(g.hi-g.lo),w=d/64,r=d%64;
 if(!r){for(int k=w;k<NW;k++)out[k-w]|=in[k]&g.pair[k];}
 else for(int k=w;k<NW;k++){uint64_t a=in[k]&g.pair[k];out[k-w]|=a>>r;if(k>w)out[k-w-1]|=a<<(64-r);}
}
Bits keep(Bits const&in,int c){Bits out;auto &g=gs[c];for(int k=0;k<NW;k++)out[k]=in[k]&~g.inv[k];shift_or(out,in,g);return out;}
Bits any(Bits const&in){Bits out=in;for(auto &g:gs)shift_or(out,in,g);return out;}
int verify(vector<int>const&net){auto x=pats;for(int c:net){auto &g=gs[c];for(int b=0;b<NW;b++){uint64_t a=x[g.i][b],z=x[g.j][b];x[g.i][b]=a&z;x[g.j][b]=a|z;}}for(int i=0;i<N-1;i++)for(int b=0;b<NW;b++){uint64_t q=x[i][b]&~x[i+1][b];if(q)return 64*b+__builtin_ctzll(q);}return -1;}
vector<int> net;int l,B;
vector<vector<Bits>> able;
vector<vector<unordered_map<int,Mask>>> cache;
vector<int> witnesses;vector<uint8_t> in;
vector<pair<int,int>> path,solution;
long long nodes,cap,queries,newmask,fullchecks,maskcuts,prunes,duplicates;
bool capped;double limit;chrono::steady_clock::time_point starttime;
void setup(vector<int>n,int budget){net=move(n);l=net.size();B=budget;able.assign(l+1,vector<Bits>(B+1));cache.clear();cache.resize(l+1,vector<unordered_map<int,Mask>>(B+1));
 Bits end{};for(int x=0;x<S;x++)if(sorted_state(x))end[x/64]|=1ull<<(x%64);for(int b=0;b<=B;b++)able[l][b]=end;
 for(int k=l-1;k>=0;k--){able[k][0]=keep(able[k+1][0],net[k]);for(int b=1;b<=B;b++){able[k][b]=keep(able[k+1][b],net[k]);auto alt=any(able[k+1][b-1]);for(int j=0;j<NW;j++)able[k][b][j]|=alt[j];}}
 // Verify recurrence against direct enumeration on deterministic sample at every suffix/budget.
 for(int k=0;k<l;k++)for(int b=0;b<=B;b++)for(int z=0;z<127;z++){unsigned x=(unsigned)(z*25717+k*613+b*71)&ALL;bool ok=has(able[k+1][b],app(x,net[k]));if(b)for(int c=0;c<G&&!ok;c++)ok|=has(able[k+1][b-1],app(x,c));assert(ok==has(able[k][b],x));}
}
Mask getmask(int k,int b,int x){
 queries++;auto &m=cache[k][b];auto it=m.find(x);if(it!=m.end())return it->second;newmask++;Mask q={{0,0,0}};
 for(int c=0;c<G;c++)if(c!=net[k]&&has(able[k+1][b-1],app(x,c)))q.a[c/64]|=1ull<<(c%64);
 m.emplace(x,q);return q;
}
int prefixstate(int x,int k){size_t j=0;for(int i=0;i<k;i++){int c=net[i];if(j<path.size()&&path[j].first==i)c=path[j++].second;x=app(x,c);}return x;}
void sync(vector<int>&v,int k){while(v.size()<witnesses.size())v.push_back(prefixstate(witnesses[v.size()],k));}
bool tryfull(){auto cand=net;for(auto [k,c]:path)cand[k]=c;int x=verify(cand);fullchecks++;if(x<0){solution=path;return true;}assert(!in[x]);in[x]=1;witnesses.push_back(x);return false;}
bool solve_one(int start,vector<int> v){
 if(++nodes>cap||(nodes%10000==0&&chrono::duration<double>(chrono::steady_clock::now()-starttime).count()>limit)){capped=true;return false;}sync(v,start);bool good=true;for(int x:v){if(!has(able[start][1],x)){prunes++;return false;}good&=has(able[start][0],x);}
 if(good){if(tryfull())return true;sync(v,start);}
 if(start==l)return false;
 vector<Mask> mm(l-start,full());int alive=l-start;
 auto add=[&](int x){for(int k=start;k<l;k++){auto &m=mm[k-start];if(!empty(m)){reduce(m,getmask(k,1,x));if(empty(m))alive--;}x=app(x,net[k]);if(!alive)break;}};
 // First process actual bad witnesses, then those already accepted by the suffix.
 for(int x:v)if(!has(able[start][0],x)){add(x);if(!alive){maskcuts++;return false;}}
 for(int x:v)if(has(able[start][0],x)){add(x);if(!alive){maskcuts++;return false;}}
 for(int k=start;k<l;k++){
  auto &m=mm[k-start];for(int c=0;c<G;c++)if(m.a[c/64]>>(c%64)&1){
   if(++nodes>cap||(nodes%10000==0&&chrono::duration<double>(chrono::steady_clock::now()-starttime).count()>limit)){capped=true;return false;}
   path.push_back({k,c});if(tryfull())return true;path.pop_back();
   int x=prefixstate(witnesses.back(),start);v.push_back(x);add(x);assert(!(m.a[c/64]>>(c%64)&1));if(!alive)return false;
  }
 }
 return false;
}
bool solve(int start,int budget,vector<int> v){
 if(budget==1)return solve_one(start,move(v));
 for(int k=start;k<=l;k++){
  sync(v,k);
  if(++nodes>cap||(nodes%10000==0&&chrono::duration<double>(chrono::steady_clock::now()-starttime).count()>limit)){capped=true;return false;}
  bool impossible=false,good=true;for(int x:v){if(!has(able[k][budget],x)){impossible=true;break;}if(!has(able[k][0],x))good=false;}
  if(impossible){prunes++;return false;}
  if(good){if(tryfull())return true;sync(v,k);for(int x:v)if(!has(able[k][budget],x)){prunes++;return false;}}
  if(!budget||k==l)return false;
  Mask m=full();for(int x:v){reduce(m,getmask(k,budget,x));if(empty(m))break;}
  vector<pair<int,vector<int>>> seen;
  for(int c=0;c<G;c++)if(m.a[c/64]>>(c%64)&1){
   auto q=v;for(int &x:q)x=app(x,c);
   bool dup=false;
   // A failed branch on an equal witness vector is still failed for this branch.
   for(auto &z:seen)if(z.second.size()==q.size()&&z.second==q){dup=true;break;}
   if(dup){duplicates++;continue;}
   path.push_back({k,c});if(solve(k+1,budget-1,q))return true;path.pop_back();if(capped)return false;
   sync(v,k);
   // New counterexamples constrain all unvisited gate choices, without revisiting failed branches.
   for(int x:v){reduce(m,getmask(k,budget,x));if(empty(m))break;}
   q=v;for(int&x:q)x=app(x,c);seen.push_back({c,move(q)});
  }
  if(empty(m))maskcuts++;
  // keep this position and search all later first-edit placements
  for(int &x:v)x=app(x,net[k]);
 }
 return false;
}
int main(int argc,char**argv){
 if(argc<5){cerr<<"usage seed edit_budget maxdeletions seconds_per_deletion [nodecap]\n";return 2;}
 for(int x=0;x<S;x++)for(int i=0;i<N;i++)if(x>>i&1)pats[i][x/64]|=1ull<<(x%64);
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){Gate g{i,j,1<<i,1<<j,(1<<i)|(1<<j)};for(int k=0;k<NW;k++){g.inv[k]=pats[i][k]&~pats[j][k];g.pair[k]=~pats[i][k]&pats[j][k];}gs.push_back(move(g));}
 ifstream f(argv[1]);int i,j;vector<int>old;while(f>>i>>j)old.push_back(gid(i,j));assert(verify(old)<0);
 int budget=atoi(argv[2]),md=atoi(argv[3]);limit=atof(argv[4]);cap=argc>5?atoll(argv[5]):3000000;
 vector<pair<int,int>>ds;for(int d=0;d<(int)old.size();d++){auto n=old;n.erase(n.begin()+d);int count=0;for(int x=0;x<S;x++){int y=x;for(int c:n)y=app(y,c);count+=!sorted_state(y);}ds.push_back({count,d});}
 sort(ds.begin(),ds.end());for(int di=0;di<min(md,(int)ds.size());di++){
  auto [bad,d]=ds[di];auto n=old;n.erase(n.begin()+d);auto st=chrono::steady_clock::now();setup(n,budget);double setupsec=chrono::duration<double>(chrono::steady_clock::now()-st).count();witnesses.clear();in.assign(S,0);path.clear();solution.clear();nodes=queries=newmask=fullchecks=maskcuts=prunes=duplicates=0;capped=false;bool impossible=false;
  for(int x=0;x<S;x++)if(!has(able[0][B],x)){impossible=true;break;}
  if(impossible){cout<<"d="<<d<<" individual DP impossible setup="<<setupsec<<"\n"<<flush;continue;}
  array<bool,N+1>seen{};unordered_map<int,int>oseen;for(int x=0;x<S;x++)if(!has(able[0][0],x)){int y=prefixstate(x,l),wt=__builtin_popcount((unsigned)x);if(!seen[wt]||!oseen.count(y)){witnesses.push_back(x);in[x]=1;seen[wt]=1;oseen[y]=x;if(witnesses.size()>=32)break;}}
  starttime=chrono::steady_clock::now();bool found=solve(0,B,witnesses);
  double sec=chrono::duration<double>(chrono::steady_clock::now()-starttime).count();
  cout<<"d="<<d<<" bad="<<bad<<" "<<(found?"FOUND":capped?"CAP":"NO")<<" setup="<<setupsec<<" sec="<<sec<<" nodes="<<nodes<<" witnesses="<<witnesses.size()<<" full="<<fullchecks<<" masks="<<newmask<<" queries="<<queries<<" prune="<<prunes<<" dup="<<duplicates<<"\n"<<flush;
  if(found){auto cand=net;for(auto [k,c]:solution)cand[k]=c;assert(verify(cand)<0);ofstream o("certificates/found-deletion-edit-dp.txt");o<<"sort 17\n";for(int c:cand)o<<gs[c].i<<" "<<gs[c].j<<"\n";return 0;}
 }
}
