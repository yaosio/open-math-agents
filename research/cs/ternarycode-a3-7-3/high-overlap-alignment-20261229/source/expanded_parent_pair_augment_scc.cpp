// Exact one-extra augmentation over every ternary translation of the three
// verified 99-code seeds. Reuse conflict masks via translation equivariance.
// Perfect matching -> implication reachability; Hall deficiency or feasible
// extra yields an independently checked 100-word code.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;constexpr int N=2187;int F[N][7];unsigned pack[N];static uint16_t plus3[N][N];int neg[N];static bool bad[N][N];W G[100],reach[100],ALL;int M[100],n;vector<int>L,R,com;int lmap[99],rmap[99],Lold[99],Rold[99];bool inU[N];uint64_t pairs,eligible,commonSkip,bothSkip,signClasses,transRepresentatives,strongSkip;static uint16_t signmap[128][N];
int low(W x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
int hd(int a,int b){unsigned x=pack[a]^pack[b];return __builtin_popcount((x|(x>>1))&0x5555);}
bool aug(int i,W&seen,W B){W q=G[i]&B&~seen;while(q){int j=low(q);q&=q-1;if(seen>>j&1)continue;seen|=W(1)<<j;if(M[j]<0||aug(M[j],seen,B)){M[j]=i;return true;}}return false;}
void save(vector<int>A){assert(A.size()>=100);A.resize(100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(!bad[A[i]][A[j]]);ofstream o("/tmp/a373-ANSWER.txt");for(int w:A){for(int v:F[w])o<<v;o<<"\n";}cout<<"ANSWER VERIFIED"<<endl;exit(0);}
void matchingOutput(){int inv[100];fill(inv,inv+n,-1);for(int j=0;j<n;j++)if(M[j]>=0)inv[M[j]]=j;W a=0,b=0,q=0;for(int i=0;i<n;i++)if(inv[i]<0)a|=W(1)<<i;q=a;while(q){int i=low(q);q&=q-1;W z=G[i]&~b;if(inv[i]>=0)z&=~(W(1)<<inv[i]);for(;z;z&=z-1){int j=low(z);b|=W(1)<<j;if(M[j]>=0&&!(a>>M[j]&1)){a|=W(1)<<M[j];q|=W(1)<<M[j];}}}vector<int>ans=com;for(W q=a;q;q&=q-1)ans.push_back(L[low(q)]);for(W q=ALL&~b;q;q&=q-1)ans.push_back(R[low(q)]);save(ans);}
void test(const vector<int>&A,const vector<int>&B,const vector<W>&aMask,const vector<W>&bMask,int t){
 int aidx[N];fill(aidx,aidx+N,-1);memset(inU,0,sizeof inU);for(int i=0;i<99;i++)aidx[A[i]]=i,inU[A[i]]=true;
 W commonA=0;L.clear();R.clear();com.clear();fill(lmap,lmap+99,-1);fill(rmap,rmap+99,-1);
 for(int j=0;j<99;j++){int w=plus3[B[j]][t];inU[w]=true;if(aidx[w]>=0){commonA|=W(1)<<aidx[w];com.push_back(w);}else{Rold[R.size()]=j;R.push_back(w);}}
 for(int i=0;i<99;i++)if(!(commonA>>i&1)){lmap[i]=L.size();Lold[L.size()]=i;L.push_back(A[i]);}
 n=L.size();assert(n==(int)R.size());if(!n)return;ALL=(W(1)<<n)-1;pairs++;
 for(int i=0;i<n;i++){G[i]=0;for(int j=0;j<n;j++)if(bad[L[i]][R[j]])G[i]|=W(1)<<j;}fill(M,M+n,-1);int size=0;for(int i=0;i<n;i++){W seen=0;size+=aug(i,seen,ALL);}if(size<n)matchingOutput();
 auto tmp=R;int ro[99];copy(Rold,Rold+n,ro);for(int j=0;j<n;j++){R[M[j]]=tmp[j];Rold[M[j]]=ro[j];rmap[ro[j]]=M[j];}
 for(int i=0;i<n;i++){G[i]=0;for(int j=0;j<n;j++)if(bad[L[i]][R[j]])G[i]|=W(1)<<j;reach[i]=G[i];assert(reach[i]>>i&1);}
 // SCC quotient: all vertices of a strongly connected component
 // have the same reachability; Tarjan emits sink components first.
 int disc[100],lo[100],co[100],stk[100],sp=0,tm=0,nc=0;fill(disc,disc+n,-1);fill(co,co+n,-1);
 W on=0,cm[100]={},ce[100]={},cr[100]={};
 auto dfs=[&](auto&&self,int u)->void{
  disc[u]=lo[u]=tm++;stk[sp++]=u;on|=W(1)<<u;
  for(W q=G[u];q;q&=q-1){int v=low(q);if(disc[v]<0){self(self,v);lo[u]=min(lo[u],lo[v]);}else if(on>>v&1)lo[u]=min(lo[u],disc[v]);}
  if(lo[u]==disc[u]){while(1){int v=stk[--sp];on&=~(W(1)<<v);co[v]=nc;cm[nc]|=W(1)<<v;if(v==u)break;}nc++;}
 };
 for(int i=0;i<n;i++)if(disc[i]<0)dfs(dfs,i);
 if(nc==1){strongSkip++;return;}
 for(int i=0;i<n;i++)for(W q=G[i];q;q&=q-1){int j=low(q);if(co[i]!=co[j]){assert(co[j]<co[i]);ce[co[i]]|=W(1)<<co[j];}}
 for(int c=0;c<nc;c++){cr[c]=cm[c];for(W q=ce[c];q;q&=q-1)cr[c]|=cr[low(q)];}
 for(int i=0;i<n;i++)reach[i]=cr[co[i]];
 // Independently compare to literal transitive closure on first 500 pairs.
 if(pairs<=500){W check[100];copy(G,G+n,check);for(int k=0;k<n;k++)for(int i=0;i<n;i++)if(check[i]>>k&1)check[i]|=check[k];for(int i=0;i<n;i++)assert(check[i]==reach[i]);}

 for(int w=0;w<N;w++)if(!inU[w]){
  W a=aMask[w];if(a&commonA){commonSkip++;continue;}eligible++;W left=0,right=0;
  while(a){int i=low(a);a&=a-1;assert(lmap[i]>=0);left|=W(1)<<lmap[i];}
  W b=bMask[plus3[w][neg[t]]];while(b){int j=low(b);b&=b-1;assert(rmap[j]>=0);right|=W(1)<<rmap[j];}
  if(left&right){bothSkip++;continue;}W cl=0;for(W q=right;q;q&=q-1){cl|=reach[low(q)];if(cl&left)break;}if(cl&left)continue;
  vector<int>ans=com;for(int i=0;i<n;i++)ans.push_back((cl>>i&1)?L[i]:R[i]);ans.push_back(w);save(ans);
 }
}
int main(int argc,char**argv){for(int i=0;i<N;i++){int q=i;for(int j=6;j>=0;j--){F[i][j]=q%3;pack[i]|=unsigned(q%3)<<(2*j);q/=3;}int v=0;for(int x:F[i])v=3*v+(3-x)%3;neg[i]=v;}
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){int z=0;for(int k=0;k<7;k++)z=3*z+(F[i][k]+F[j][k])%3;plus3[i][j]=z;bad[i][j]=hd(i,j)<3;}
 int s;cin>>s;vector<vector<int>>P(s,vector<int>(99));vector<vector<W>>m(s,vector<W>(N));for(int a=0;a<s;a++){for(int&w:P[a])cin>>w;for(int i=0;i<N;i++){for(int j=0;j<99;j++)if(bad[i][P[a][j]])m[a][i]|=W(1)<<j;if(!m[a][i]){auto Z=P[a];Z.push_back(i);save(Z);}}}

 auto start=chrono::steady_clock::now();for(int i=0;i<s;i++)for(int j=i+1;j<s;j++){if(j<1087)continue;test(P[i],P[j],m[i],m[j],0);if(pairs%2000==0)cout<<"pairs "<<pairs<<" strongskip "<<strongSkip<<" eligible "<<eligible<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}cout<<"END pairs "<<pairs<<" strongskip "<<strongSkip<<" eligible "<<eligible<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
