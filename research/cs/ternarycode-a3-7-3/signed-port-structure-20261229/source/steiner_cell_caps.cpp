// Independent exact extension maxima of each 2-coordinate slice in fixed
// degree-28/27 rooted shells. Each slice is a <=243-vertex clique problem.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;
int F[2187][7]; vector<vector<unsigned char>> D(2187,vector<unsigned char>(2187));U adj[128];uint64_t nodes;bool cap;int limit=1000000;
int low(U a){uint64_t x=a;return x?__builtin_ctzll(x):64+__builtin_ctzll(uint64_t(a>>64));}
int pc(U a){return __builtin_popcountll(uint64_t(a))+__builtin_popcountll(uint64_t(a>>64));}
bool dfs(U q,int need){if(++nodes>limit){cap=true;return false;}if(!need)return true;if(pc(q)<need)return false;int V[128],C[128],n=0,c=0;U p=q;while(q){c++;U r=q;while(r){int i=low(r);U b=U(1)<<i;r&=~b;q&=~b;r&=~adj[i];V[n]=i;C[n++]=c;}}
 for(int k=n-1;k>=0;k--){if(C[k]<need)return false;int i=V[k];U b=U(1)<<i;if(dfs(p&adj[i],need-1))return true;if(cap)return false;p&=~b;}return false;}
int main(int argc,char**argv){
 for(int i=0;i<2187;i++){int z=i;for(int k=6;k>=0;k--)F[i][k]=z%3,z/=3;}
 for(int i=0;i<2187;i++)for(int j=0;j<i;j++){int d=0;for(int k=0;k<7;k++)d+=F[i][k]!=F[j][k];D[i][j]=D[j][i]=d;}
 int id,n,count=0;ifstream in(argv[1]);auto start=chrono::steady_clock::now();
 while(in>>id>>n){vector<int>S(n+1);S[0]=0;for(int i=1;i<=n;i++)in>>S[i];vector<int>W;for(int i=0;i<2187;i++){bool ok=true;for(int s:S)if(D[i][s]<3){ok=false;break;}if(ok)W.push_back(i);}
 uint64_t work=0;int caps=0;cout<<id;
 for(int a=0;a<7;a++)for(int b=a+1;b<7;b++){
 vector<int>V[9];int fixed[9]={};for(int w:W)V[3*F[w][a]+F[w][b]].push_back(w);for(int s:S)fixed[3*F[s][a]+F[s][b]]++;
 for(int c=0;c<9;c++){int m=V[c].size(),upper=min(m,18-fixed[c]);if(m>128){cout<<" "<<upper;caps++;continue;}
 for(int i=0;i<m;i++){adj[i]=0;for(int j=0;j<m;j++)if(D[V[c][i]][V[c][j]]>=3)adj[i]|=U(1)<<j;}
 U all=m==128?~U(0):(U(1)<<m)-1;nodes=0;cap=false;while(upper>0){bool ans=dfs(all,upper);if(cap){caps++;break;}if(ans)break;upper--;}work+=nodes;cout<<" "<<upper;
 }}
 cout<<" "<<work<<" "<<caps<<"\n";cout.flush();count++;
 if(count%5==0)cerr<<"checked "<<count<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 }}
