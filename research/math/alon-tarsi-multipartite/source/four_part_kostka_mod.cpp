#include <bits/stdc++.h>
using namespace std;using ull=uint64_t;using ll=long long;
int k,N,d,mod;struct Block{ull mask;int w;};vector<Block> by[64];unordered_map<ull,int> memo;
int kostka(int a,int b,int c,int e){
 int l1=e-3,l2=c-2,l3=b-1,l4=a;ll s=0;
 for(int u=l2;u<=l1;u++)for(int v=l3;v<=l2;v++){
  int w=3*d-u-v;
  if(w<l4||w>l3)continue;
  int lo=max({v,2*d-v,d}), hi=min(u,2*d-w);
  if(hi>=lo)s+=hi-lo+1;
 }
 return s%mod;
}
int run(ull M){
 if(!M)return 1%mod;
 auto j=memo.find(M);if(j!=memo.end())return j->second;
 int i=__builtin_ctzll(M);ll z=0;
 for(auto b:by[i])if((b.mask&M)==b.mask){
  ull B=b.mask;int parity=0;
  while(B){int v=__builtin_ctzll(B);B&=B-1;parity^=(__builtin_popcountll(M&((1ULL<<v)-1))&1);}
  int w=run(M^b.mask);
  z+=(parity?-1LL:1LL)*b.w*w;
  z%=mod;
 }
 int ans=(z+mod)%mod;memo.emplace(M,ans);return ans;
}
int main(int argc,char**argv){k=stoi(argv[1]);mod=stoi(argv[2]);N=4*k;d=2*(k-1);if(N>=64)return 1;
 int target=2*(N-1),num=0;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
  int e=target-a-b-c;if(e<=c||e>=N)continue;
  int w=kostka(a,b,c,e);if(!w)continue;
  ull B=(1ULL<<a)|(1ULL<<b)|(1ULL<<c)|(1ULL<<e);++num;
  for(int i:{a,b,c,e})by[i].push_back({B,w});
 }
 auto t=chrono::steady_clock::now();
 cout<<"k="<<k<<" n=4 mod="<<mod<<" D="<<run((1ULL<<N)-1)<<" blocks="<<num<<" states="<<memo.size()<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
