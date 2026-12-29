// Exact occupancy layer count for 33 full fibers: 3D tail slice <=12, degree<=2, cycles mult3, plane cap6.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using L=unsigned long long;
int F[27][3],deg[27],cnt[3][3];U adj[27],planes[3][3];int D[27][27];L H[13],H0[13],nodes=0;
int pop(U x){return __builtin_popcount(x);}
bool cycles(U Q){U R=Q;while(R){U b=R&-R,s=b,front=b;while(front){U nb=0,p=front;while(p){U x=p&-p;p-=x;nb|=adj[__builtin_ctz(x)];}front=nb&Q&~s;s|=front;}R&=~s;bool cyc=true;U p=s;while(p){U x=p&-p;p-=x;if(pop(adj[__builtin_ctz(x)]&Q)!=2){cyc=false;break;}}if(cyc&&pop(s)%3)return false;}return true;}
void dfs(U Q,U A,int k){
 nodes++;if(k>=9){H[k]++;if(!(Q&1)&&pop(Q&adj[0])<=4&&cnt[0][0]<=5&&cnt[1][0]<=5&&cnt[2][0]<=5)H0[k]++;}
 if(k==12||k+pop(A)<9)return;
 while(A){U b=A&-A;A-=b;int i=__builtin_ctz(b);bool ok=true;for(int c=0;c<3;c++)if(cnt[c][F[i][c]]==6){ok=false;break;}if(!ok)continue;
  U nn=Q&adj[i];int d=pop(nn);if(d>2)continue;
  U q=nn;while(q){U z=q&-q;q-=z;if(deg[__builtin_ctz(z)]>=2){ok=false;break;}}if(!ok)continue;
  deg[i]=d;q=nn;while(q){U z=q&-q;q-=z;deg[__builtin_ctz(z)]++;}for(int c=0;c<3;c++)cnt[c][F[i][c]]++;
  U R=Q|b;if(cycles(R))dfs(R,A,k+1);
  for(int c=0;c<3;c++)cnt[c][F[i][c]]--;q=nn;while(q){U z=q&-q;q-=z;deg[__builtin_ctz(z)]--;}deg[i]=0;
 }
}
int main(){auto t=chrono::steady_clock::now();for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)F[i][j]=x%3,x/=3;}for(int i=0;i<27;i++)for(int j=0;j<27;j++){int d=0;for(int c=0;c<3;c++)d+=F[i][c]!=F[j][c];D[i][j]=d;if(d==1)adj[i]|=1u<<j;}dfs(0,(1u<<27)-1,0);for(int i=9;i<=12;i++)cout<<i<<" "<<H[i]<<" "<<H0[i]<<"\n";cerr<<"nodes "<<nodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";}
