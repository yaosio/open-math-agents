// Exact support enumeration of all >=6 cells in one triple projection.
// Universal closed-six component geometry. >=7 cells isolated from >=6,
// so treating every >=6 cell as a possible six vertex is a relaxation.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;const U ALL=(U(1)<<27)-1;
U N[27],far3[27];int D[27][27],P[27][3];
int pc(U x){return __builtin_popcount(x);}int first(U x){return __builtin_ctz(x);}
bool check_add(U m,int v){
 U adj=m&N[v];if(pc(adj)>2)return false;
 for(U p=adj;p;p&=p-1)if(pc(m&N[first(p)])>2)return false;
 U comp=0,todo=U(1)<<v;
 while(todo){int j=first(todo);todo&=todo-1;if(comp>>j&1)continue;comp|=U(1)<<j;todo|=m&N[j]&~comp;}
 int n=pc(comp);if(n>9)return false;if(n<=3)return true;
 int root=-1;for(U p=comp;p;p&=p-1)if(pc(comp&N[first(p)])==1){root=first(p);break;}
 bool cyc=root<0;if(cyc){if(n%3)return false;root=first(comp);}
 U colors[3]={};int prev=-1,j=root;
 for(int k=0;k<n;k++){
  int color=k%3;
  if(colors[color]&~far3[j])return false;
  colors[color]|=U(1)<<j;U next=N[j]&comp;if(prev>=0)next&=~(U(1)<<prev);
  if(k+1<n){if(!next)return false;prev=j;j=first(next);}
 }
 return true;
}
uint64_t hist[28];int mx=0;vector<U> best;vector<U> high[13];
void dfs(U m,U remains){
 int k=pc(m);hist[k]++;if(k>=10&&k<=12)high[k].push_back(m);if(k>mx)mx=k,best.clear();if(k==mx)best.push_back(m);
 while(remains){U b=remains&-remains;remains-=b;int v=first(b);if(check_add(m|b,v))dfs(m|b,remains);}
}
int main(){
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}
 for(int i=0;i<27;i++)for(int j=0;j<27;j++){int d=0;for(int k=0;k<3;k++)d+=P[i][k]!=P[j][k];D[i][j]=d;if(d==1)N[i]|=U(1)<<j;if(d==3)far3[i]|=U(1)<<j;}
 auto t=chrono::steady_clock::now();dfs(0,ALL);cout<<"max >=6 support "<<mx<<" literal maximal-cardinality masks "<<best.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 uint64_t total=0;for(int i=0;i<=mx;i++)cout<<i<<":"<<hist[i]<<" ",total+=hist[i];cout<<" total "<<total<<endl;
 // Quotient maximum masks by all 6^3 coordinate-symbol permutations
 // and 6 coordinate permutations (1296 transformations).
 vector<array<int,3>>perms;array<int,3>q{0,1,2};do{perms.push_back(q);}while(next_permutation(q.begin(),q.end()));
 vector<array<int,27>>G;
 for(auto p:perms)for(auto a:perms)for(auto b:perms)for(auto c:perms){array<int,27>g;for(int i=0;i<27;i++)g[i]=9*a[P[i][p[0]]]+3*b[P[i][p[1]]]+c[P[i][p[2]]];G.push_back(g);}
 for(int k=12;k>=10;k--){set<U> unseen(high[k].begin(),high[k].end());int orbits=0;cout<<"cardinality "<<k<<" masks "<<unseen.size()<<endl;
 while(!unseen.empty()){U a=*unseen.begin();orbits++;int sz=0;for(auto&g:G){U b=0;for(U p=a;p;p&=p-1)b|=U(1)<<g[first(p)];sz+=unseen.erase(b);}cout<<"orbit "<<orbits<<" size "<<sz<<" mask "<<a<<endl;}}
}
