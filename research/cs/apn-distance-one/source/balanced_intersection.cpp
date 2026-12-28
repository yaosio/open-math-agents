// Incremental exact Walsh projection search. All potential extensions
// live in A_U=intersection_{u in U}(A+u), where A={a: W(a)=1}.
// After adjoining x, A_{U+<x>}=A_U intersect(A_U+x).
// If fewer than 2^n-2^dim(U) candidates survive, no complete space exists.
#include <vector>
#include <set>
#include <iostream>
#include <cassert>
#include <cstdint>
using namespace std;
int n,m,N;vector<int>W;vector<uint64_t>nodes,prune;vector<vector<unsigned char>>mark;bool hit=false;
void dfs(int last,int mask,int k,const vector<int>&A,const vector<int>&basis){
 nodes[k]++;
 if(k==n){hit=true;cout<<"WITNESS V basis";for(int x:basis)cout<<" "<<x;cout<<"\n";return;}
 if(A.size()<(size_t)((1<<n)-(1<<k))){prune[k]++;return;}
 auto &M=mark[k];for(int x:A)M[x]=1;
 for(int x:A){
   if(hit)break;
   int p=31-__builtin_clz((unsigned)x);
   if(x&mask||p<=last||p>m-(n-k))continue;
   vector<int>B;for(int a:A)if(M[a^x])B.push_back(a);
   if(B.size()<(size_t)((1<<n)-(1<<(k+1)))){prune[k+1]++;continue;}
   vector<int>U=basis;U.push_back(x);
   dfs(p,mask|(1<<p),k+1,B,U);
 }
 for(int x:A)M[x]=0;
}
int main(){
 int sz;cin>>n>>sz;m=2*n;N=1<<m;assert(sz==(1<<n)+1);
 vector<int>S(sz);for(int &x:S)cin>>x;
 set<int>D;for(int i=0;i<sz;i++)for(int j=0;j<i;j++)assert(S[i]!=S[j]&&D.insert(S[i]^S[j]).second);
 int z=0;for(int x:S)z^=x;W.assign(N,0);for(int x:S)W[x^z]=1;
 for(int h=1;h<N;h*=2)for(int i=0;i<N;i+=2*h)for(int j=i;j<i+h;j++){int a=W[j],b=W[j+h];W[j]=a+b;W[j+h]=a-b;}
 vector<int>A;for(int i=1;i<N;i++)if(W[i]==1)A.push_back(i);
 nodes.assign(n+1,0);prune.assign(n+1,0);mark.assign(n,vector<unsigned char>(N));
 cout<<"balanced characters "<<A.size()<<"\n";
 dfs(-1,0,0,A,{});
 cout<<"WITNESS "<<hit<<" nodes";for(auto x:nodes)cout<<" "<<x;cout<<" pruned";for(auto x:prune)cout<<" "<<x;cout<<"\n";
}
