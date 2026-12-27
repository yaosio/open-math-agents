#include<bits/stdc++.h>
using namespace std;using W=array<int8_t,32>;using M=bitset<256>;
int S[13],N[32],C[32],E[32],x[32],idx[13],core[6]={0,1,2,4,8,15};
int y[32],X[32],sg[32][32],root[16];vector<int>Z,J;
constexpr int P=257;int mat[32][32],freec[32],piv[32],rnk,nfree,acc[32],inv[257];bitset<257> can[32][33];vector<int>active[33];
vector<W> D[2][256];M masks[16],shifted[16][256];int row[16];const W*sol[16];
long long freeNodes=0,signedCount=0,liftNodes=0,pairTests=0;bool cap=false;int capSigned=100000,capLift=1000000;
int mod(int x){x%=P;if(x<0)x+=P;return x;}
bool verify(){
 for(int g=0;g<32;g++){int r=0;for(int j=0;j<32;j++)r+=x[g^j]*y[j];if(abs(r)>E[g])return false;}
 for(int u=0;u<32;u++){int w=0;for(int j=0;j<32;j++)w+=sg[u][j]*y[j];if(abs(w)+abs(X[u])>11)return false;}
 return true;
}
vector<W>*cur;
void free_rec(int d){
 if(cap)return;
 for(int i:active[d])if(!can[i][d][mod(acc[i])])return;
 if(d==nfree){freeNodes++;for(int i=0;i<rnk;i++){int z=mod(-acc[i]);if(z>P/2)z-=P;int j=J[piv[i]];if(abs(z)>N[j]||((z-N[j])&1))return;y[j]=z;}
  if(verify()){W v;for(int j=0;j<32;j++)v[j]=y[j];cur->push_back(v);if(++signedCount>capSigned)cap=true;}return;
 }
 int c=freec[d],j=J[c];for(int v=-N[j];v<=N[j];v+=2){y[j]=v;for(int i=0;i<rnk;i++)acc[i]+=v*mat[i][c];free_rec(d+1);for(int i=0;i<rnk;i++)acc[i]-=v*mat[i][c];if(cap)return;}
}
void modsolve(){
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
 fill(acc,acc+32,0);fill(y,y+32,0);free_rec(0);
}
void make(int sign,int mask){
 fill(x,x+32,0);x[0]=sign?2:-2;
 for(int i=0;i<13;i++)x[S[i]]+=idx[i]>=0&&(mask>>idx[i]&1)?-1:1;
 for(int u=0;u<32;u++){X[u]=0;for(int j=0;j<32;j++)X[u]+=sg[u][j]*x[j];if(abs(X[u])>11)return;}
 cur=&D[sign][mask];modsolve();
}
bool small_ok(int k){
 int B[19];for(int i=0;i<6;i++)B[i]=core[i]&((1<<k)-1);
 for(int i=0;i<13;i++){int w=0;if(idx[i]>=0)for(int j=0;j<k;j++)if(row[1<<j]>>idx[i]&1)w|=1<<j;B[i+6]=(S[i]<<k)|w;}
 int C[512]={},cap=2<<(4-k),pa[512]={},used=0;set<int> planes;
 for(int i=0;i<19;i++)for(int j=0;j<i;j++){int d=B[i]^B[j];if(++C[d]>cap)return false;
  if(k==4){if(d==0)return false;int p=(1<<i)|(1<<j);if(C[d]==1)pa[d]=p;else if(planes.insert(p|pa[d]).second){if(used&(p|pa[d]))return false;used|=p|pa[d];}}
 }
 return true;
}
bool joint_pair(const W&a,const W&b,const W&c){
 pairTests++;
 for(int j=0;j<32;j++)for(int s:{-1,1})for(int t:{-1,1}){int v=N[j]+s*a[j]+t*b[j]+s*t*c[j];if(v<0||v%4)return false;}
 return true;
}
bool inverse_ok(int k,vector<int>*B=nullptr){
 int n=1<<k;for(int j=0;j<32;j++){int W[16];W[0]=N[j];for(int u=1;u<n;u++)W[u]=(*sol[u])[j];
  for(int h=1;h<n;h*=2)for(int v=0;v<n;v+=2*h)for(int w=0;w<h;w++){int a=W[v+w],b=W[v+w+h];W[v+w]=a+b;W[v+w+h]=a-b;}
  for(int w=0;w<n;w++){if(W[w]<0||W[w]%n||(k==4&&W[w]>16))return false;if(B&&W[w])B->push_back(512|(j<<4)|w);}
 }return true;
}
bool verify_full(){
 vector<int>A(core,core+6);
 for(int i=0;i<13;i++){int w=0;if(idx[i]>=0)for(int j=0;j<4;j++)if(row[1<<j]>>idx[i]&1)w|=1<<j;A.push_back((S[i]<<4)|w);}
 if(!inverse_ok(4,&A)||A.size()!=49)return false;
 bool used[1024]={};for(int x:A){if(used[x])return false;used[x]=true;}
 fill(used,used+1024,false);used[0]=true;for(int i=0;i<49;i++)for(int j=0;j<i;j++)used[A[i]^A[j]]=true;
 if(!all_of(used,used+1024,[](bool v){return v;}))return false;
 cout<<"WITNESS ";for(int x:A)cout<<x<<",";cout<<endl;return true;
}
bool rec(int k);
bool assign(int k,int left){
 if(++liftNodes>capLift){cap=true;return false;}if(cap)return false;
 int t=1<<k;
 if(!left){if(!inverse_ok(k+1))return false;return rec(k+1);}
 int best=-1;vector<const W*> V;
 for(int u=t;u<2*t;u++)if(left>>(u-t)&1){
  vector<const W*> Q;for(auto &a:D[root[u]>0][row[u]]){
   bool ok=true;for(int v=t;v<2*t;v++)if(!(left>>(v-t)&1))if(!joint_pair(a,*sol[v],*sol[u^v])){ok=false;break;}
   if(ok)Q.push_back(&a);
  }
  if(Q.empty())return false;
  if(best<0||Q.size()<V.size()){best=u;V.swap(Q);if(V.size()==1)break;}
 }
 for(auto a:V){sol[best]=a;if(assign(k,left^(1<<(best-t))))return true;if(cap)return false;}return false;
}
bool rec(int k){
 if(cap)return false;
 if(k==4)return verify_full();
 int t=1<<k;M A=masks[t];for(int u=1;u<t;u++)A&=shifted[u^t][row[u]];
 for(int m=A._Find_first();m<256;m=A._Find_next(m)){
  row[t]=m;for(int u=1;u<t;u++)row[u^t]=row[u]^m;
  if(!small_ok(k+1))continue;
  if(assign(k,(1<<t)-1))return true;
  if(cap)return false;
 }return false;
}
int main(){
 for(int i=1;i<P;i++)for(int j=1;j<P;j++)if(i*j%P==1){inv[i]=j;break;}
 for(int u=0;u<32;u++)for(int j=0;j<32;j++)sg[u][j]=__builtin_parity(u&j)?-1:1;
 for(int u=1;u<16;u++){root[u]=0;for(int x:core)root[u]+=sg[u][x];assert(abs(root[u])==2);}
 int id;while(cin>>id){for(int&v:S)cin>>v;for(int&v:N)cin>>v;fill(C,C+32,0);C[0]=6;for(int v:S)C[v]++;
 Z.clear();for(int g=0;g<32;g++){E[g]=-16;for(int j=0;j<32;j++)E[g]+=C[j]*N[g^j];assert(E[g]>=0);if(E[g]==0)Z.push_back(g);}
 bool span[32]={};span[0]=true;int k=0,f=0;for(int i=0;i<13;i++){int v=S[i];if(!span[v]){bool t[32];copy(span,span+32,t);for(int j=0;j<32;j++)if(t[j])span[j^v]=true;idx[i]=-1;k++;}else idx[i]=f++;}assert(k==5&&f==8);
 J.clear();for(int j=0;j<32;j++)if(N[j])J.push_back(j);sort(J.begin(),J.end(),[](int a,int b){return N[a]>N[b];});
 auto t=chrono::steady_clock::now();cap=false;freeNodes=signedCount=liftNodes=pairTests=0;int n[2]={};
 for(int s=0;s<2;s++)for(int m=0;m<256;m++){D[s][m].clear();if(!cap)make(s,m);if(!D[s][m].empty())n[s]++;}
 for(int u=1;u<16;u++){masks[u].reset();for(int m=0;m<256;m++)if(!D[root[u]>0][m].empty())masks[u].set(m);for(int v=0;v<256;v++){shifted[u][v].reset();for(int m=0;m<256;m++)if(masks[u][m^v])shifted[u][v].set(m);}}
 bool ok=rec(0);cout<<id<<" zero "<<Z.size()<<" masks "<<n[0]<<","<<n[1]<<" signed "<<signedCount<<" lift "<<liftNodes<<" pairs "<<pairTests<<" result "<<(ok?"WITNESS":cap?"CAP":"NO")<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
}
