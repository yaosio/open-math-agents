// Independent exact check of all supplied Lyons 71-word mixed-code
// representatives: no third slice of size28. This does NOT re-enumerate the
// 480 mixed pair equivalence classes. Source: pinned gist 50442eb4...
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;int F[729][6],D[729][729];W adj[128];uint64_t nodes;
int low(W q){U a=q;return a?__builtin_ctzll(a):64+__builtin_ctzll(U(q>>64));}int pc(W q){return __builtin_popcountll(U(q))+__builtin_popcountll(U(q>>64));}
bool dfs(W p,int need){nodes++;if(!need)return true;if(pc(p)<need)return false;
 int V[128],C[128],n=0,c=0;W q=p;
 while(q){c++;W r=q;while(r){int i=low(r);W b=W(1)<<i;r&=~b;q&=~b;r&=~adj[i];V[n]=i;C[n++]=c;}}
 for(int j=n-1;j>=0;j--){if(C[j]<need)return false;int i=V[j];W b=W(1)<<i;if(dfs(p&adj[i],need-1))return true;p&=~b;}return false;}
int main(int argc,char**argv){for(int i=0;i<729;i++){int z=i;for(int j=5;j>=0;j--)F[i][j]=z%3,z/=3;}for(int i=0;i<729;i++)for(int j=0;j<729;j++)for(int k=0;k<6;k++)D[i][j]+=F[i][k]!=F[j][k];
 ifstream in(argv[1]);int n,aut,idx=0;auto t=chrono::steady_clock::now();
 while(in>>n>>aut){assert(n==36||n==37);vector<int>S(71);for(int&x:S){in>>x;assert(x>=0&&x<729);}for(int i=0;i<71;i++)for(int j=0;j<i;j++)assert(D[S[i]][S[j]]+((i<n)!=(j<n))>=3);
 vector<int>P;for(int a=0;a<729;a++){bool ok=true;for(int b:S)if(D[a][b]<2){ok=false;break;}if(ok)P.push_back(a);}assert(P.size()<128);
 for(int i=0;i<(int)P.size();i++){adj[i]=0;for(int j=0;j<(int)P.size();j++)if(D[P[i]][P[j]]>=3)adj[i]|=W(1)<<j;}
 nodes=0;assert(!dfs((W(1)<<P.size())-1,28));cout<<idx++<<" "<<n<<" "<<P.size()<<" 28 excluded "<<nodes<<endl;
 }
 assert(idx==480);cerr<<"all480 supplied cases verified, seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
