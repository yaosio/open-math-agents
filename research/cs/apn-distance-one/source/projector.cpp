// Exact projector search for normalized odd Sidon set S size 2^n+1.
// Every APN distance-one witness would require a totally singular n-space
// of Q(a)=wt(a.S)/2 mod2. For nonsingular Q, K=M V and pair sums transform
// by inverse polar matrix. RREF tree rejects as soon as two collision
// differences appear. No false negatives in this scope.
#include <vector>
#include <set>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <cstdint>
using namespace std;
int n,m,N;vector<int>S,M,Q,D,H;vector<uint64_t>nodes,prune;bool hit; bool control=false;
int parity(unsigned x){return __builtin_parity(x);}
int mv(int x){int y=0;for(int i=0;i<m;i++)if(x>>i&1)y^=M[i];return y;}
int dot(int x,int y){return parity(x&y);}
void dfs(int last,int mask,int k,const vector<int>&span,const vector<int>&basis,int num){
 nodes[k]++;
 if(k==n){
  if(num==1){hit=!control;cout<<"WITNESS V basis";for(int x:basis)cout<<" "<<x;cout<<" K basis";for(int x:basis)cout<<" "<<mv(x);cout<<endl;}
  return;
 }
 for(int p=last+1;p<=m-(n-k);p++)for(int x=1<<p;x<(1<<(p+1));x++){
  if(hit)return;
  if(x&mask||Q[x])continue;
  bool orth=true;for(int b:basis)if(dot(x,mv(b))){orth=false;break;}if(!orth)continue;
  int z=num;for(int v:span){z+=D[v^x];if(z>1&&!control)break;}
  if(z>1&&!control){prune[k+1]++;continue;}
  vector<int>T=span,U=basis;for(int v:span)T.push_back(v^x);U.push_back(x);
  dfs(p,mask|(1<<p),k+1,T,U,z);
 }
}
int main(int argc,char**argv){control=argc>1;
 int sz;cin>>n>>sz;m=2*n;N=1<<m;assert(sz==(1<<n)+1);S.resize(sz);for(int &x:S)cin>>x;
 set<int>A;for(int i=0;i<sz;i++)for(int j=0;j<i;j++)assert(A.insert(S[i]^S[j]).second&&S[i]!=S[j]);
 int s=0;for(int x:S)s^=x;for(int&x:S)x^=s;
 // M columns for quadratic weight mod4 polar form, Q any linear functional.
 M.assign(m,0);Q.assign(N,0);
 for(int i=0;i<m;i++)for(int x:S)if(x>>i&1)M[i]^=x;
 int zeros=0;
 for(int a=0;a<N;a++){int w=0;for(int x:S)w+=dot(a,x);assert(!(w%2));Q[a]=(w/2)%2;zeros+=!Q[a];}
 H.assign(N,-1);bool invert=true;
 for(int a=0;a<N;a++){int b=mv(a);if(H[b]>=0)invert=false;H[b]=a;}
 cout<<"dim "<<n<<" size "<<sz<<" nonsingular "<<invert<<" zeros "<<zeros<<endl;
 if(!invert){cout<<"UNRESOLVED degenerate"<<endl;return 2;}
 if(zeros==(N/2-(1<<(n-1)))){cout<<"EXCLUDED elliptic no n-dimensional totally singular subspace"<<endl;return 0;}
 assert(zeros==(N/2+(1<<(n-1))));
 D.assign(N,0);for(int a:A){assert(H[a]>0);D[H[a]]=1;}
 nodes.assign(n+1,0);prune.assign(n+1,0);hit=false;
 dfs(-1,0,0,{0},{},0);
 cout<<"SUSPECT "<<hit<<" nodes";for(auto a:nodes)cout<<" "<<a;cout<<" pruned";for(auto a:prune)cout<<" "<<a;cout<<endl;
 return 0;
}
