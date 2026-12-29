// Independent include/exclude clique and literal distance reconstruction.
// Verify exhaustive translated 12-clique catalogue and all two-label extensions.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;int F[243][5],pool[3][54],K[9];W adj[108];uint64_t nodes,leafcount;unordered_set<U>cover;
int hd(int a,int b){int d=0;for(int k=0;k<5;k++)d+=F[a][k]!=F[b][k];return d;}
int sum5(int a,int b){int x=0;for(int k=0;k<5;k++)x=3*x+(F[a][k]+F[b][k])%3;return x;}
int low(W x){U a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll(U(x>>64));}
int pc(W x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
int bound(W p){W C[108];int n=0;while(p){int i=low(p);W b=W(1)<<i;p&=~b;int j;for(j=0;j<n;j++)if(!(C[j]&adj[i])){C[j]|=b;break;}if(j==n)C[n++]=b;}return n;}
int pivot(W p){int at=-1,d=-1;for(W q=p;q;q&=q-1){int i=low(q),a=pc(p&~adj[i]);if(a>d)at=i,d=a;}return at;}
bool has(W p,int need){nodes++;if(!need)return true;if(pc(p)<need||bound(p)<need)return false;int i=pivot(p);W b=W(1)<<i;p&=~b;return has(p&adj[i],need-1)||has(p,need);}
void enumerate(W p,int need,U chosen){nodes++;if(!need){assert(cover.count(chosen));leafcount++;return;}if(pc(p)<need||bound(p)<need)return;int i=pivot(p);W b=W(1)<<i;p&=~b;enumerate(p&adj[i],need-1,chosen|(U(1)<<i));enumerate(p,need,chosen);}
int main(int argc,char**argv){for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;}ifstream in(argv[1]);int id,o,j,m,completed=0;auto t=chrono::steady_clock::now();
 while(in>>id>>o>>j>>m){for(int&k:K)in>>k;for(auto&g:pool)for(int&x:g)in>>x;vector<array<int,12>>rep(m);vector<int>mult(m);int idx[243];fill(idx,idx+243,-1);for(int k=0;k<54;k++)idx[pool[0][k]]=k;
 cover.clear();for(int k=0;k<m;k++){in>>mult[k];for(int&x:rep[k])in>>x;unordered_set<U>local;for(int a:K){U z=0;for(int w:rep[k]){int q=idx[sum5(w,a)];assert(q>=0);z|=U(1)<<q;}assert(pc(z)==12);local.insert(z);}assert(local.size()==mult[k]);for(U z:local)assert(cover.insert(z).second);}
 for(int a=0;a<54;a++){adj[a]=0;for(int b=0;b<54;b++)if(hd(pool[0][a],pool[0][b])>=3)adj[a]|=W(1)<<b;}
 nodes=0;assert(!has((W(1)<<54)-1,13));leafcount=0;enumerate((W(1)<<54)-1,12,0);assert(leafcount==cover.size());uint64_t enum_nodes=nodes,ext_nodes=0;
 for(auto&X:rep){vector<pair<int,int>>Y;for(int a=1;a<=2;a++)for(int w:pool[a]){bool ok=true;for(int x:X)if(hd(w,x)<2)ok=false;if(ok)Y.push_back({a,w});}
  int n=Y.size();for(int a=0;a<n;a++){adj[a]=0;for(int b=0;b<n;b++)if(hd(Y[a].second,Y[b].second)+(Y[a].first!=Y[b].first)>=3)adj[a]|=W(1)<<b;}
  nodes=0;assert(!has((W(1)<<n)-1,22));ext_nodes+=nodes;
 }
 cout<<id<<" outer "<<o<<" inner "<<j<<" labeled12 "<<cover.size()<<" reps "<<m<<" enum nodes "<<enum_nodes<<" ext nodes "<<ext_nodes<<" verified"<<endl;completed++;
 }
 cerr<<"independently verified "<<completed<<" families seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
