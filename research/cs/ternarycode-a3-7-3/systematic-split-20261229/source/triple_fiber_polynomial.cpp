// Exact local code counts in disjoint 4D blocks for full-triple anchor branch.
#include <bits/stdc++.h>
using namespace std;using U=__uint128_t;using L=unsigned long long;int F[81][4],fiber[3];U adj[81];L hist[10][4],nodes;
int dist(int a,int b){int d=0;for(int c=0;c<4;c++)d+=F[a][c]!=F[b][c];return d;}
int first(U q){L a=(L)q;if(a)return __builtin_ctzll(a);return 64+__builtin_ctzll((L)(q>>64));}
void dfs(U P,int k,int t){nodes++;hist[k][t]++;if(k==9)return;while(P){int x=first(P);P^=(U)1<<x;int j=F[x][3];fiber[j]++;assert(fiber[j]<=3);dfs(P&adj[x],k+1,t+(fiber[j]==3));fiber[j]--;}}
int main(){
 for(int x=0;x<81;x++){int z=x;for(int i=3;i>=0;i--)F[x][i]=z%3,z/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++)if(dist(i,j)>=3)adj[i]|=(U)1<<j;
 int a=0,b=39,c=78;
 for(int w=0;w<=3;w++){
  memset(fiber,0,sizeof fiber);memset(hist,0,sizeof hist);nodes=0;U P=0;
  for(int x=0;x<81;x++)if(min({dist(x,a),dist(x,b),dist(x,c)})+w>=3)P|=(U)1<<x;
  auto t=chrono::steady_clock::now();if(w==0){fiber[0]=3;dfs(P,3,1);}else dfs(P,0,0);
  for(int k=0;k<=9;k++)for(int j=0;j<=3;j++)if(hist[k][j])cout<<w<<" "<<k<<" "<<j<<" "<<hist[k][j]<<"\n";
  cerr<<w<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
 }
}
