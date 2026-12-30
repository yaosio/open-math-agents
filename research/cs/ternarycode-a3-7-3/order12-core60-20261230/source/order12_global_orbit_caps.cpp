// Exact global orbit-subset capacities; assumes NO symmetry of the code.
// Each selected word belongs to exactly one cyclic orbit.
#include<bits/stdc++.h>
using namespace std;
constexpr int N=2187;int F[N][7],pw[7]={729,243,81,27,9,3,1};
int pi[7]={3,4,2,1,0,5,6},si[7]={5,5,4,2,2,3,0};vector<array<int,3>>P;
int g(int x){int y=0;for(int i=0;i<7;i++)y+=pw[pi[i]]*P[si[i]][F[x][i]];return y;}
int hd(int x,int y){int d=0;for(int i=0;i<7;i++)d+=F[x][i]!=F[y][i];return d;}
uint32_t adj[24];long long nodes=0;
unordered_map<uint32_t,uint8_t>memo;
int alpha(uint32_t m){
 nodes++;if(!m)return 0;auto it=memo.find(m);if(it!=memo.end())return it->second;
 int best=-1,bd=-1;uint32_t q=m;while(q){int v=__builtin_ctz(q);q&=q-1;int d=__builtin_popcount(adj[v]&m);if(d>bd)bd=d,best=v;}
 if(bd==0)return __builtin_popcount(m);
 uint32_t b=1u<<best;int a=max(alpha(m^b),1+alpha(m&~(b|adj[best])));memo[m]=a;return a;
}
int cap(vector<int>v){
 int n=v.size();assert(n<=24);
 for(int i=0;i<n;i++){adj[i]=0;for(int j=0;j<n;j++)if(i!=j&&hd(v[i],v[j])<3)adj[i]|=1u<<j;}
 memo.clear();return alpha((1u<<n)-1);
}
int main(){
 array<int,3>p={0,1,2};do{P.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(int x=0;x<N;x++)for(int j=0;j<7;j++)F[x][j]=x/pw[j]%3;
 bitset<N> seen;vector<vector<int>>O;
 for(int x=0;x<N;x++)if(!seen[x]){vector<int>o;int y=x;do{o.push_back(y);seen[y]=1;y=g(y);}while(y!=x);O.push_back(o);}
 assert(O.size()==216&&seen.count()==N);
 vector<int>c;for(int i=0;i<(int)O.size();i++){c.push_back(cap(O[i]));cout<<"o "<<i<<" "<<c.back();for(int x:O[i])cout<<" "<<x;cout<<"\n";}
 int tight=0;for(int i=0;i<(int)O.size();i++)for(int j=i+1;j<(int)O.size();j++){
  vector<int>v=O[i];v.insert(v.end(),O[j].begin(),O[j].end());int b=cap(v);
  assert(b<=c[i]+c[j]&&b>=max(c[i],c[j]));if(b<c[i]+c[j]){cout<<"p "<<i<<" "<<j<<" "<<b<<"\n";tight++;}
 }
 cerr<<"orbits "<<O.size()<<" pair caps "<<tight<<" recursive nodes "<<nodes<<"\n";
}
