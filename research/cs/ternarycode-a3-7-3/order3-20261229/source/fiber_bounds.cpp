// Enumerate 4-trit codes through 0, one normalized nonzero word of d=3 or d=4; cross-fiber distance 2. Complete, with multiplicity duplicates harmless.
#include <array>
#include <iostream>
#include <cstdint>
#include <algorithm>
#include <vector>
using namespace std;using U=__uint128_t;constexpr int N=81; U adj[N],far2[N]; int W[N][4]; U all=(U(1)<<81)-1;int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}int first(U x){auto l=(uint64_t)x;return l?__builtin_ctzll(l):64+__builtin_ctzll((uint64_t)(x>>64));}
int maxcl(U p,int bound=0){if(!p)return 0;int best=0;while(p){if(pop(p)<=best)break;int v=first(p);p^=U(1)<<v;best=max(best,1+maxcl(p&adj[v]));if(best>=bound&&bound>0)return best;}return best;}
long long cnt[10]{};int mx[10]{};vector<int> cur;vector<int> exA[10];
void dfs(U P,U available,int n){if(n>=3){cnt[n]++;int b=maxcl(available);if(b>mx[n]){mx[n]=b;exA[n]=cur;}}if(n==9)return;while(P){int v=first(P);P^=U(1)<<v;cur.push_back(v);dfs(P&adj[v],available&far2[v],n+1);cur.pop_back();}}
int main(){for(int i=0;i<N;i++){int x=i;for(int j=3;j>=0;j--){W[i][j]=x%3;x/=3;}}for(int x=0;x<N;x++)for(int y=0;y<N;y++){int d=0;for(int j=0;j<4;j++)d+=W[x][j]!=W[y][j];if(d>=3)adj[x]|=U(1)<<y;if(d>=2)far2[x]|=U(1)<<y;}
// For every A with size >=2, translate a word to 0 and normalize another to 0111 (13) or 1111 (40). Enumerate arbitrary remaining words in ascending order (not requiring >v).
for(int v:{13,40}){cur={0,v};dfs(adj[0]&adj[v],far2[0]&far2[v],2);}for(int n=3;n<=9;n++){cout<<n<<" A sets "<<cnt[n]<<" max partner "<<mx[n]<<" example";for(auto x:exA[n])cout<<' '<<x;cout<<'\n';}}
