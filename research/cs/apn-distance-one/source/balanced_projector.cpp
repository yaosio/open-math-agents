// Exact projection criterion, including singular quadratic forms.
// Normalized |S|=2^n+1 Sidon, XOR S=0. V is admissible iff
// each nonzero a in V has character sum 1, by Fourier inversion.
#include <vector>
#include <set>
#include <iostream>
#include <cassert>
#include <cstdint>
using namespace std;
int n,m,N;vector<int>W;vector<uint64_t>nodes,prune;bool hit=false;
void dfs(int last,int mask,int k,const vector<int>&span,const vector<int>&basis){
 nodes[k]++;
 if(k==n){hit=true;cout<<"WITNESS V basis";for(int x:basis)cout<<" "<<x;cout<<"\n";return;}
 for(int p=last+1;p<=m-(n-k);p++)for(int x=1<<p;x<(1<<(p+1));x++){
   if(hit)return;
   if(x&mask||W[x]!=1)continue;
   bool ok=true;for(int v:span){if(W[x^v]!=1){ok=false;break;}}
   if(!ok){prune[k+1]++;continue;}
   vector<int>T=span,U=basis;for(int v:span)T.push_back(x^v);U.push_back(x);
   dfs(p,mask|(1<<p),k+1,T,U);
 }
}
int main(){
 int sz;cin>>n>>sz;m=2*n;N=1<<m;assert(sz==(1<<n)+1);
 vector<int>S(sz);for(int &x:S)cin>>x;
 set<int>D;for(int i=0;i<sz;i++)for(int j=0;j<i;j++)assert(S[i]!=S[j]&&D.insert(S[i]^S[j]).second);
 int z=0;for(int x:S)z^=x;W.assign(N,0);for(int x:S)W[x^z]=1;
 for(int h=1;h<N;h*=2)for(int i=0;i<N;i+=2*h)for(int j=i;j<i+h;j++){int a=W[j],b=W[j+h];W[j]=a+b;W[j+h]=a-b;}
 int count=0;for(int x:W)count+=x==1;
 nodes.assign(n+1,0);prune.assign(n+1,0);
 cout<<"balanced characters "<<count<<"\n";
 dfs(-1,0,0,{0},{});
 cout<<"WITNESS "<<hit<<" nodes";for(auto x:nodes)cout<<" "<<x;cout<<" pruned";for(auto x:prune)cout<<" "<<x;cout<<"\n";
}
