// Certified LP-dual loss screen in fixed candidate union.
// For rank row r with nonnegative multiplier a, if all its vertices
// are incompatible with a chosen valid partial code, lose a*rhs from
// the global dual upper bound. Sum losses exceeding bound-100 proves
// this partial code cannot extend to 100 within the candidate union.
// Enumerate compatible pairs and triples, using subset-mask intersections.
#include<bits/stdc++.h>
using namespace std;constexpr int M=512;using B=bitset<M>;
struct Row{vector<int> v;long long w;B mask;vector<B> kill;};
int main(){int n,m;long long budget;cin>>n>>m>>budget;assert(n<=M);vector<int>W(n);for(int&x:W)cin>>x;vector<Row>R(m);vector<B>K(n);B all;
auto d=[](int a,int b){int c=0;for(int z=0;z<7;z++,a/=3,b/=3)c+=(a%3!=b%3);return c;};
for(int i=0;i<n;i++){all.set(i);for(int j=0;j<i;j++)if(d(W[i],W[j])<3)K[i].set(j),K[j].set(i);}
for(auto&r:R){int s;cin>>s>>r.w;r.v.resize(s);for(int&i:r.v)cin>>i,r.mask.set(i);r.kill.resize(1<<s);r.kill[0]=all;for(int p=1;p<(1<<s);p++){int z=__builtin_ctz(p);r.kill[p]=r.kill[p&(p-1)]&K[r.v[z]];}}
long long np=0,nt=0,bp=0,bt=0,maxp=0,maxt=0,sample=0;
for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(!K[u][v]){
 ++np;B blocked=K[u]|K[v],C=all&~blocked;C.reset(u);C.reset(v);for(int x=0;x<=v;x++)C.reset(x);
 long long base=0;array<long long,M>loss{};for(auto&r:R){int p=0;for(int j=0;j<(int)r.v.size();j++)if(!blocked[r.v[j]])p|=1<<j;if(!p){base+=r.w;continue;}B Z=C&r.kill[p];for(size_t x=Z._Find_first();x<M;x=Z._Find_next(x))loss[x]+=r.w;}
 maxp=max(maxp,base);if(base>budget){++bp;if(sample++<10)cout<<"PAIR "<<W[u]<<" "<<W[v]<<" loss "<<base<<"\n";}
 for(size_t x=C._Find_first();x<M;x=C._Find_next(x)){++nt;long long q=base+loss[x];maxt=max(maxt,q);if(q>budget){++bt;if(sample++<10)cout<<"TRIPLE "<<W[u]<<" "<<W[v]<<" "<<W[x]<<" loss "<<q<<"\n";}}
}
cout<<"pairs "<<np<<" forbidden "<<bp<<" maxloss "<<maxp<<" triples "<<nt<<" forbidden "<<bt<<" maxloss "<<maxt<<" budget "<<budget<<"\n";
}
