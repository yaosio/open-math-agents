// Independent quotient graph reconstruction and include/exclude search.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;W adj[108],all;int target,F[2187][7],G[108][3];uint64_t nodes;int low(W q){U a=q;return a?__builtin_ctzll(a):64+__builtin_ctzll(U(q>>64));}int pc(W q){return __builtin_popcountll(U(q))+__builtin_popcountll(U(q>>64));}
int hd(int a,int b){int d=0;for(int j=0;j<7;j++)d+=F[a][j]!=F[b][j];return d;}
int ub(W p){W C[108];int n=0;while(p){int i=low(p);W b=W(1)<<i;p&=~b;int j;for(j=0;j<n;j++)if(!(C[j]&adj[i])){C[j]|=b;break;}if(j==n)C[n++]=b;}return n;}
bool dfs(W p,int need){nodes++;if(!need)return true;if(pc(p)<need||ub(p)<need)return false;int i=-1,val=-1;for(W q=p;q;q&=q-1){int j=low(q),d=pc(p&~adj[j]);if(d>val)i=j,val=d;}assert(i>=0);W b=W(1)<<i;p&=~b;return dfs(p&adj[i],need-1)||dfs(p,need);}
int main(int argc,char**argv){for(int i=0;i<2187;i++){int q=i;for(int j=6;j>=0;j--)F[i][j]=q%3,q/=3;}ifstream in(argv[1]);int id,ns=0;auto t=chrono::steady_clock::now();all=(W(1)<<108)-1;
 while(in>>id){set<int>words;for(int i=0;i<108;i++)for(int j=0;j<3;j++){in>>G[i][j];assert(words.insert(G[i][j]).second);}for(int i=0;i<108;i++){assert(hd(G[i][0],G[i][1])>=3&&hd(G[i][0],G[i][2])>=3&&hd(G[i][1],G[i][2])>=3);adj[i]=0;for(int j=0;j<108;j++)if(i!=j){bool ok=true;for(int a:G[i])for(int b:G[j])if(hd(a,b)<3)ok=false;if(ok)adj[i]|=W(1)<<j;}}
  int sg[4];for(int&i:sg)in>>i;for(int i=0;i<5;i++){W p=all;int k=i?33:34;if(i)for(int j=0;j<108;j++)for(int w:G[j])if(hd(w,sg[i-1])<3){p&=~(W(1)<<j);break;}nodes=0;bool ok=dfs(p,k);cout<<id<<" "<<i<<" "<<(ok?10:20)<<" "<<nodes<<endl;if(ok)return 1;ns++;}
 }
 cerr<<"independent cases "<<ns<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
