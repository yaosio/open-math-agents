// Exact global orbit-subset capacities; assumes NO symmetry of the code.
// Each selected word belongs to exactly one cyclic orbit.
#include<bits/stdc++.h>
using namespace std;
constexpr int N=2187;int F[N][7],pw[7]={729,243,81,27,9,3,1};
int pi[7]={3,4,2,1,0,5,6},si[7]={5,5,4,2,2,3,0};vector<array<int,3>>P;
int g(int x){int y=0;for(int i=0;i<7;i++)y+=pw[pi[i]]*P[si[i]][F[x][i]];return y;}
int hd(int x,int y){int d=0;for(int i=0;i<7;i++)d+=F[x][i]!=F[y][i];return d;}
uint64_t adj[36];long long nodes=0;
unordered_map<uint64_t,uint8_t>memo;
int alpha(uint64_t m){
 nodes++;if(!m)return 0;auto it=memo.find(m);if(it!=memo.end())return it->second;
 int best=-1,bd=-1;uint64_t q=m;while(q){int v=__builtin_ctzll(q);q&=q-1;int d=__builtin_popcountll(adj[v]&m);if(d>bd)bd=d,best=v;}
 if(bd==0)return __builtin_popcountll(m);
 uint64_t b=1ull<<best;int a=max(alpha(m^b),1+alpha(m&~(b|adj[best])));memo[m]=a;return a;
}
int cap(vector<int>v){
 int n=v.size();assert(n<=36);
 for(int i=0;i<n;i++){adj[i]=0;for(int j=0;j<n;j++)if(i!=j&&hd(v[i],v[j])<3)adj[i]|=1ull<<j;}
 memo.clear();return alpha((1ull<<n)-1);
}
int main(){
 array<int,3>p={0,1,2};do{P.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(int x=0;x<N;x++)for(int j=0;j<7;j++)F[x][j]=x/pw[j]%3;
 bitset<N> seen;vector<vector<int>>O;
 for(int x=0;x<N;x++)if(!seen[x]){vector<int>o;int y=x;do{o.push_back(y);seen[y]=1;y=g(y);}while(y!=x);O.push_back(o);}
 assert(O.size()==216&&seen.count()==N);
 vector<int>c(216);int C[216][216]={};string line;while(getline(cin,line)){istringstream s(line);char t;s>>t;if(t=='o'){int i,a;s>>i>>a;assert(i>=0&&i<216);c[i]=a;}else if(t=='p'){int i,j,a;s>>i>>j>>a;C[i][j]=C[j][i]=a;}}
 for(int i=0;i<216;i++)assert(c[i]>0);
 int tried=0,tight=0;auto start=chrono::steady_clock::now();bool caphit=false;
 for(int i=0;i<216&&!caphit;i++)for(int j=i+1;j<216&&!caphit;j++)if(C[i][j])for(int k=j+1;k<216;k++)if(C[i][k]&&C[j][k]){
  if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>90){caphit=true;break;}
  int b=min({c[i]+c[j]+c[k],C[i][j]+c[k],C[i][k]+c[j],C[j][k]+c[i],(C[i][j]+C[i][k]+C[j][k])/2});
  vector<int>v=O[i];v.insert(v.end(),O[j].begin(),O[j].end());v.insert(v.end(),O[k].begin(),O[k].end());int a=cap(v);assert(a<=b);
  tried++;if(a<b){tight++;cout<<"t "<<i<<" "<<j<<" "<<k<<" "<<a<<" "<<b<<"\n";}
 }
 cerr<<"triangles tried "<<tried<<" tight "<<tight<<" nodes "<<nodes<<" cap "<<caphit<<"\n";
}
