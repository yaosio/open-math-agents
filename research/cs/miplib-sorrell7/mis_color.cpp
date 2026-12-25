// Exact maximum independent set via greedy coloring of compatibility graph.
// Input: n, then n conflict-neighbor bitsets as lists, then optional incumbent.
#include<bits/stdc++.h>
using namespace std;
constexpr int L=8;
struct M{array<uint64_t,L>a{};bool any()const{for(auto x:a)if(x)return true;return false;}
 int first()const{for(int i=0;i<L;i++)if(a[i])return 64*i+__builtin_ctzll(a[i]);return -1;}
 int pop()const{int r=0;for(auto x:a)r+=__builtin_popcountll(x);return r;}
 void set(int i){a[i/64]|=1ULL<<(i%64);} void clr(int i){a[i/64]&=~(1ULL<<(i%64));}
 bool has(int i)const{return a[i/64]>>(i%64)&1;}
 M intersect(M const&b)const{M c;for(int i=0;i<L;i++)c.a[i]=a[i]&b.a[i];return c;}
 M diff(M const&b)const{M c;for(int i=0;i<L;i++)c.a[i]=a[i]&~b.a[i];return c;}
};
int n;vector<M>A,B;vector<int>cur,best;long long nodes=0,cap;bool stopped=false;
void expand(M P){
 if(++nodes>cap){stopped=true;return;}
 if(cur.size()+P.pop()<=best.size())return;
 // One color group is a clique of conflicts. Greedy partition supplies a
 // valid bound for every prefix of the compatibility-clique ordering.
 int ord[512],col[512],tot=0,c=0;
 M remain=P;
 while(remain.any()){
  c++;M avail=remain;
  while(avail.any()){
   int v=avail.first();ord[tot]=v;col[tot++]=c;remain.clr(v);avail.clr(v);avail=avail.intersect(B[v]);
  }
 }
 for(int j=tot-1;j>=0;j--){
  if(stopped||cur.size()+col[j]<=best.size())return;
  int v=ord[j];cur.push_back(v);M Q=P.intersect(A[v]);
  if(!Q.any()){if(cur.size()>best.size())best=cur;}
  else expand(Q);
  cur.pop_back();P.clr(v);
 }
}
int main(int ac,char**av){
 cap=ac>1?atoll(av[1]):100000000;cin>>n;if(n>512)return 2;
 vector<vector<int>>adj(n);vector<int>perm(n),inv(n);iota(perm.begin(),perm.end(),0);
 for(int i=0;i<n;i++){int k;cin>>k;adj[i].resize(k);for(int&j:adj[i])cin>>j;}
 // Low conflict degree first in greedy color/clique construction; benchmark.
 sort(perm.begin(),perm.end(),[&](int a,int b){return adj[a].size()>adj[b].size();});
 for(int i=0;i<n;i++)inv[perm[i]]=i;
 A.resize(n);B.resize(n);M U;for(int i=0;i<n;i++)U.set(i);
 for(int i=0;i<n;i++){for(int x:adj[perm[i]])B[i].set(inv[x]);A[i]=U.diff(B[i]);A[i].clr(i);}
 int k;if(cin>>k){for(int i=0,j;i<k;i++){cin>>j;best.push_back(inv[j]);}}
 for(int i=0;i<(int)best.size();i++)for(int j=0;j<i;j++)assert(!B[best[i]].has(best[j]));
 mt19937 rng(119733);for(int attempt=0;attempt<32;attempt++){vector<int>Z;M P=U;
  while(P.any()){int b=-1,d=INT_MAX;for(M q=P;q.any();){int v=q.first();q.clr(v);int c=B[v].intersect(P).pop();
    if(c<d||(c==d&&(rng()&3)==0)){d=c;b=v;}}
   Z.push_back(b);P=P.intersect(A[b]);}
  if(Z.size()>best.size())best=Z;
 }
 auto t=chrono::steady_clock::now();expand(U);
 cout<<(stopped?"UNKNOWN":"EXACT")<<" "<<best.size()<<" "<<nodes<<" "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
 for(int v:best)cout<<perm[v]<<" ";cout<<"\n";
}
