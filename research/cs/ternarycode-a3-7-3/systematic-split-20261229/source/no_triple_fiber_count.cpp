// Count ternary length4 distance-3 subsets with each coordinate symbol occupancy <=2.
#include <bits/stdc++.h>
using namespace std;using U=__uint128_t;using L=unsigned long long;int F[81][4],cnt[4][3];U adj[81];L hist[7],nodes;
int dist(int a,int b){int d=0;for(int c=0;c<4;c++)d+=F[a][c]!=F[b][c];return d;}
int first(U q){L a=(L)q;if(a)return __builtin_ctzll(a);return 64+__builtin_ctzll((L)(q>>64));}
bool add(int x){for(int c=0;c<4;c++)if(cnt[c][F[x][c]]>=2)return false;for(int c=0;c<4;c++)cnt[c][F[x][c]]++;return true;}
void undo(int x){for(int c=0;c<4;c++)cnt[c][F[x][c]]--;}
void dfs(U P,int k){nodes++;hist[k]++;if(k==6)return;while(P){int x=first(P);P^=(U)1<<x;if(!add(x))continue;dfs(P&adj[x],k+1);undo(x);}}
int main(){
 for(int x=0;x<81;x++){int z=x;for(int i=3;i>=0;i--)F[x][i]=z%3,z/=3;}
 int a=0,b=39; // 1110
 for(int i=0;i<81;i++)for(int j=0;j<81;j++)if(dist(i,j)>=3)adj[i]|=(U)1<<j;
 for(int w=0;w<=3;w++){
  memset(cnt,0,sizeof cnt);memset(hist,0,sizeof hist);nodes=0;U P=0;
  for(int x=0;x<81;x++)if(min(dist(x,a),dist(x,b))+w>=3)P|=(U)1<<x;
  auto t=chrono::steady_clock::now();if(w==0){assert(add(a)&&add(b));dfs(P,2);}else dfs(P,0);
  cout<<w;for(auto n:hist)cout<<" "<<n;cout<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
 }
}
