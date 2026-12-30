// Greedy compatible partial sets that force weighted dual rows empty.
// A resulting core is an exact exclusion within fixed candidate union;
// no search failure used. Randomized top-choice selection for diversity.
#include<bits/stdc++.h>
using namespace std;constexpr int M=512;using B=bitset<M>;
struct Row{vector<int> v;long long w;B mask;vector<B>kill;};
int main(int argc,char**argv){int runs=atoi(argv[1]),n,m;long long budget;cin>>n>>m>>budget;vector<int>W(n);for(int&x:W)cin>>x;vector<Row>R(m);vector<B>K(n);B all;
auto d=[](int a,int b){int c=0;for(int z=0;z<7;z++,a/=3,b/=3)c+=(a%3!=b%3);return c;};
for(int i=0;i<n;i++){all.set(i);for(int j=0;j<i;j++)if(d(W[i],W[j])<3)K[i].set(j),K[j].set(i);}
for(auto&r:R){int s;cin>>s>>r.w;r.v.resize(s);for(int&i:r.v)cin>>i,r.mask.set(i);r.kill.resize(1<<s);r.kill[0]=all;for(int p=1;p<(1<<s);p++){int z=__builtin_ctz(p);r.kill[p]=r.kill[p&(p-1)]&K[r.v[z]];}}
auto loss=[&](B blocked){long long q=0;for(auto&r:R)if((r.mask&~blocked).none())q+=r.w;return q;};
mt19937 rng(283);set<vector<int>>seen;map<int,int>hist;int fail=0;for(int t=0;t<runs;t++){
 vector<int>S;B blocked,C=all;long long q=0;while(q<=budget&&C.any()&&S.size()<60){
  array<long long,M>a{};for(auto&r:R){int p=0;for(int j=0;j<(int)r.v.size();j++)if(!blocked[r.v[j]])p|=1<<j;if(!p)continue;B Z=C&r.kill[p];for(size_t x=Z._Find_first();x<M;x=Z._Find_next(x))a[x]+=r.w;}
  vector<int>V;for(size_t x=C._Find_first();x<M;x=C._Find_next(x))V.push_back(x);
  // Prioritize exact immediate loss; near ties random, with mild coverage.
  sort(V.begin(),V.end(),[&](int u,int v){long long x=a[u]*100+(K[u]&C).count(),y=a[v]*100+(K[v]&C).count();if(x!=y)return x>y;return u<v;});
  int k=t%4==0?1:1+(t%9);int v=V[rng()%min(k,(int)V.size())];S.push_back(v);blocked|=K[v];C&=~K[v];C.reset(v);q+=a[v];
 }
 if(q<=budget){++fail;continue;}assert(q==loss(blocked));
 shuffle(S.begin(),S.end(),rng);for(int i=0;i<(int)S.size();){B z;for(int j=0;j<(int)S.size();j++)if(i!=j)z|=K[S[j]];long long v=loss(z);if(v>budget){S.erase(S.begin()+i);q=v;}else i++;}
 sort(S.begin(),S.end());if(seen.insert(S).second){hist[S.size()]++;cout<<q<<" "<<S.size();for(int v:S)cout<<" "<<v;cout<<"\n";}
}
cerr<<"runs "<<runs<<" distinct "<<seen.size()<<" fail "<<fail<<" ;";for(auto [k,v]:hist)cerr<<" size"<<k<<"="<<v;cerr<<"\n";
}
