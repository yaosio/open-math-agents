#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int rootSign=2;int S[13],N[32],C[32],E[32],x[32],idx[13];
vector<int>Z,AA,BB;
int y[32],Y[32],X[32];int sg[32][32];
long long nodes=0,match=0,valid=0;
vector<int> leftvals;unordered_map<U,vector<U>> tab;
bool verify(){
 for(int g=0;g<32;g++){int r=0;for(int j=0;j<32;j++)r+=x[g^j]*y[j];if(abs(r)>E[g])return false;}
 for(int u=0;u<32;u++){int w=0;for(int j=0;j<32;j++)w+=sg[u][j]*y[j];if(abs(w)+abs(X[u])>11)return false;}
 return true;
}
constexpr int P=251;
int mat[32][32],freec[32],piv[32],rnk,nfree,acc[32],inv[251];bitset<251> can[32][33];vector<int> active[33];
vector<int> J;
int mod(int x){x%=P;if(x<0)x+=P;return x;}
bool free_rec(int d){
 for(int i:active[d])if(!can[i][d][mod(acc[i])])return false;
 if(d==nfree){nodes++;for(int i=0;i<rnk;i++){int z=mod(-acc[i]);if(z>P/2)z-=P;int j=J[piv[i]];if(abs(z)>N[j]||((z-N[j])&1))return false;y[j]=z;}
  match++;if(verify()){valid++;return true;}return false;
 }
 int c=freec[d],j=J[c];for(int v=-N[j];v<=N[j];v+=2){y[j]=v;for(int i=0;i<rnk;i++)acc[i]+=v*mat[i][c];if(free_rec(d+1))return true;for(int i=0;i<rnk;i++)acc[i]-=v*mat[i][c];}
 return false;
}
bool modsolve(){
 int n=J.size(),m=Z.size();for(int i=0;i<m;i++)for(int j=0;j<n;j++)mat[i][j]=mod(x[Z[i]^J[j]]);
 rnk=nfree=0;for(int j=0;j<n;j++){
  int r=rnk;while(r<m&&!mat[r][j])r++;
  if(r==m){freec[nfree++]=j;continue;}
  for(int k=0;k<n;k++)swap(mat[r][k],mat[rnk][k]);int a=inv[mat[rnk][j]];
  for(int k=0;k<n;k++)mat[rnk][k]=mod(mat[rnk][k]*a);
  for(int i=0;i<m;i++)if(i!=rnk&&mat[i][j]){int a=mat[i][j];for(int k=0;k<n;k++)mat[i][k]=mod(mat[i][k]-a*mat[rnk][k]);}
  piv[rnk++]=j;
 }
 for(int d=0;d<=nfree;d++)active[d].clear();
 for(int i=0;i<rnk;i++){
  can[i][nfree].reset();int j=J[piv[i]];for(int v=-N[j];v<=N[j];v+=2)can[i][nfree].set(mod(-v));
  for(int d=nfree-1;d>=0;d--){can[i][d].reset();int c=freec[d],k=J[c];for(int v=-N[k];v<=N[k];v+=2){int r=mod(-v*mat[i][c]);auto a=can[i][d+1];if(r)can[i][d]|=(a<<r)|(a>>(P-r));else can[i][d]|=a;}}
  for(int d=0;d<=nfree;d++)if(!can[i][d].all())active[d].push_back(i);
 }
 fill(acc,acc+32,0);fill(y,y+32,0);return free_rec(0);
}
bool check(int mask){
 fill(x,x+32,0);x[0]=rootSign;
 for(int i=0;i<13;i++)x[S[i]]+=idx[i]>=0&&(mask>>idx[i]&1)?-1:1;
 for(int u=0;u<32;u++){X[u]=0;for(int j=0;j<32;j++)X[u]+=sg[u][j]*x[j];if(abs(X[u])>11)return false;}
 return modsolve();
}
using M=bitset<256>;M masks[16],shifted[16][256];int row[16],root[16],core[6]={0,1,2,4,8,15};
long long linNodes=0;
bool rec(int k){
 linNodes++;if(k==4)return true;
 int t=1<<k;M a=masks[t];for(int u=1;u<t;u++)a&=shifted[u^t][row[u]];
 for(int m=a._Find_first();m<256;m=a._Find_next(m)){row[t]=m;for(int u=1;u<t;u++)row[u^t]=row[u]^m;if(rec(k+1))return true;}return false;
}
int main(){for(int u=1;u<16;u++){root[u]=0;for(int c:core)root[u]+=__builtin_parity(u&c)?-1:1;assert(abs(root[u])==2);}for(int i=1;i<P;i++)for(int j=1;j<P;j++)if(i*j%P==1){inv[i]=j;break;}
 for(int u=0;u<32;u++)for(int j=0;j<32;j++)sg[u][j]=__builtin_parity(u&j)?-1:1;
 int id;while(cin>>id){for(int&v:S)cin>>v;for(int&v:N)cin>>v;fill(C,C+32,0);C[0]=6;for(int v:S)C[v]++;
 Z.clear();for(int g=0;g<32;g++){E[g]=-16;for(int j=0;j<32;j++)E[g]+=C[j]*N[g^j];assert(E[g]>=0);if(E[g]==0)Z.push_back(g);}
 bool span[32]={};span[0]=true;int k=0,f=0;for(int i=0;i<13;i++){int v=S[i];if(!span[v]){bool t[32];copy(span,span+32,t);for(int j=0;j<32;j++)if(t[j])span[j^v]=true;idx[i]=-1;k++;}else idx[i]=f++;}assert(k==5&&f==8);
 AA.clear();BB.clear();long long pa=1,pb=1;J.clear();for(int j=0;j<32;j++)if(N[j])J.push_back(j);sort(J.begin(),J.end(),[](int a,int b){return N[a]<N[b];});for(int j:J)if(pa<=pb)AA.push_back(j),pa*=N[j]+1;else BB.push_back(j),pb*=N[j]+1;
 auto t=chrono::steady_clock::now();nodes=match=valid=0;linNodes=0;
 M A[2];for(int sign=0;sign<2;sign++){rootSign=sign?2:-2;for(int m=255;m>=0;m--)if(check(m))A[sign].set(m);}
 for(int u=1;u<16;u++){masks[u]=A[root[u]>0];for(int v=0;v<256;v++){shifted[u][v].reset();for(int m=0;m<256;m++)if(masks[u][m^v])shifted[u][v].set(m);}}
 bool ok=rec(0);cout<<id<<" masks "<<A[0].count()<<","<<A[1].count()<<" lin "<<linNodes<<" result "<<(ok?"OPEN":"NO")<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
}
