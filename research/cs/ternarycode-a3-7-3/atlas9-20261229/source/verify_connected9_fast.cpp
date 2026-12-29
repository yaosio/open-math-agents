// Independent rooted Hamming-action canonicalization and exact literal coloring.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;using U=__uint128_t;using L=uint64_t;
struct Hash{size_t operator()(U a)const{return ((L)a*0x9e3779b97f4a7c15ULL)^((L)(a>>64)*0x517cc1b727220a95ULL);}};
int F[243][5],dist[243][243];int P3[5]={81,27,9,3,1};vector<int>N[243];vector<array<unsigned char,243>> maps,T;
int comp[6][9];
U pack(vector<int> W){sort(W.begin(),W.end());U z=0;for(int x:W)z=(z<<8)|x;return z;}
vector<int> unpack(U z,int n){vector<int>a(n);for(int i=n-1;i>=0;i--){a[i]=int(z&255);z>>=8;}return a;}
U canon(const vector<int>&W){
 int n=W.size();vector<L> h(n);for(int i=0;i<n;i++){int c[6]={};for(int j:W)c[dist[W[i]][j]]++;for(int d=0;d<6;d++)h[i]=h[i]*10+c[d];}
 L besth=0;int cnt=n+1;for(int i=0;i<n;i++){int c=count(h.begin(),h.end(),h[i]);if(c<cnt||(c==cnt&&h[i]<besth))cnt=c,besth=h[i];}
 U best=~(U)0;unsigned char a[9],b[9];
 for(int i=0;i<n;i++)if(h[i]==besth){for(int j=0;j<n;j++)a[j]=T[W[i]][W[j]];for(auto&M:maps){for(int j=0;j<n;j++)b[j]=M[a[j]];sort(b,b+n);U z=0;for(int j=0;j<n;j++)z=z*256+b[j];if(z<best)best=z;}}
 return best;
}
bool rec(const vector<int>&W,vector<int>A,int rem){
 if(!rem)return true;int i=-1,best=10;for(int j=0;j<(int)W.size();j++)if(rem>>j&1){int d=__builtin_popcount((unsigned)A[j]);if(!d)return false;if(d<best)i=j,best=d;}
 int p=A[i];int r=rem^(1<<i);while(p){int b=p&-p;p-=b;int u=__builtin_ctz((unsigned)b);auto B=A;bool ok=true;for(int j=0;j<(int)W.size();j++)if(r>>j&1){B[j]&=comp[dist[W[i]][W[j]]][u];if(!B[j]){ok=false;break;}}if(ok&&rec(W,B,r))return true;}return false;
}
bool feasible(const vector<int>&W){if(W.empty())return true;vector<int>A(W.size(),511);A[0]=1;for(int i=1;i<(int)W.size();i++)if(dist[W[0]][W[i]]==1){A[i]=1<<4;break;}return rec(W,A,(1<<W.size())-1);}
bool star(const vector<int>&W){for(int x:W){int n=0;for(int y:W)n+=dist[x][y]==1;if(n>4)return true;}return false;}
int main(){
 for(int i=0;i<243;i++)for(int c=0;c<5;c++)F[i][c]=i/P3[c]%3;
 for(int i=0;i<243;i++)for(int j=0;j<243;j++){int d=0;for(int c=0;c<5;c++)d+=F[i][c]!=F[j][c];dist[i][j]=d;if(d==1)N[i].push_back(j);}
 for(int d=1;d<6;d++)for(int a=0;a<9;a++)for(int b=0;b<9;b++)if(d+(a/3!=b/3)+(a%3!=b%3)>=3)comp[d][a]|=1<<b;
 for(int i=0;i<243;i++){array<unsigned char,243>v;for(int j=0;j<243;j++){int z=0;for(int c=0;c<5;c++)z+=((F[j][c]-F[i][c]+3)%3)*P3[c];v[j]=z;}T.push_back(v);}
 vector<int>p={0,1,2,3,4};do{for(int m=0;m<32;m++){array<unsigned char,243>v;for(int j=0;j<243;j++){int z=0;for(int c=0;c<5;c++)z+=((F[j][p[c]]*(1+((m>>c)&1)))%3)*P3[c];v[j]=z;}maps.push_back(v);}}while(next_permutation(p.begin(),p.end()));
 int count;cin>>count;vector<vector<int>>parents(count,vector<int>(8));for(auto&w:parents)for(int&x:w)cin>>x;unordered_set<U,Hash>rawset,C;
 int pass=0,raw=0,skip=0;auto t=chrono::steady_clock::now();
 for(auto&W:parents){if(!feasible(W))continue;pass++;set<int>A;for(int x:W)for(int y:N[x])if(find(W.begin(),W.end(),y)==W.end())A.insert(y);for(int x:A){raw++;auto Q=W;Q.push_back(x);if(star(Q)){skip++;continue;}U z=pack(Q);if(!rawset.insert(z).second)continue;C.insert(canon(Q));}
 if(pass%500==0)cerr<<pass<<" raw "<<raw<<" unique "<<C.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";}
 int imp=0,minimum=0;for(U x:C){auto W=unpack(x,9);if(feasible(W))continue;imp++;bool yes=true;for(int i=0;i<9;i++){auto Q=W;Q.erase(Q.begin()+i);if(!feasible(Q)){yes=false;break;}}if(yes){minimum++;cout<<"MIN";for(int y:W)cout<<" "<<y;cout<<"\n";}}
 cerr<<"parents "<<pass<<" raw "<<raw<<" star "<<skip<<" raw distinct "<<rawset.size()<<" canonical "<<C.size()<<" infeasible "<<imp<<" minimal "<<minimum<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
