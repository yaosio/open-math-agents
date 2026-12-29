// Exact occupancy layer count for 33 full fibers: 3D tail slice <=12, degree<=2, cycles mult3, plane cap6.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using L=unsigned long long;
int F[27][3],deg[27],cnt[3][3];U adj[27],planes[3][3];int D[27][27];L H[13],H0[13],nodes=0;
int pop(U x){return __builtin_popcount(x);}
bool cycles(U Q){
 // BFS shortest path distances within each component; even when cyclic, modulus three is
 // consistent iff cycle length is divisible by three. Equal line residues require distance >=3.
 U R=Q;
 while(R){
  int s=__builtin_ctz(R);U seen=1u<<s;int color[27];fill(color,color+27,-1);color[s]=0;
  int queue[27],f=0,e=0;queue[e++]=s;bool cy=true;
  while(f<e){int i=queue[f++];U q=adj[i]&Q;if(pop(q)!=2)cy=false;
   while(q){U b=q&-q;q-=b;int j=__builtin_ctz(b);
    if(color[j]<0){color[j]=color[i]+1;seen|=b;queue[e++]=j;}
    
   }
  }
  if(cy&&e%3)return false;
  // Walk from an endpoint, or around cycle, so line labels are consecutive mod3.
  int u=s;for(int i=0;i<e;i++)if(pop(adj[queue[i]]&Q)<=1){u=queue[i];break;}
  int order[27],k=0,prev=-1;U visited=0;
  while(!(visited&(1u<<u))){order[k++]=u;visited|=1u<<u;U q=adj[u]&Q&~visited;if(!q)break;prev=u;u=__builtin_ctz(q);}
  if(k!=e)return false;
  for(int a=0;a<k;a++)for(int b=a+3;b<k;b+=3)if(D[order[a]][order[b]]<=2)return false;
  R&=~seen;
 }
 return true;
}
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
