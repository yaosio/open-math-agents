// Exact minimum new spectral cost by omitted-vertex row, with inverse T split interval pruning.
#include<bits/stdc++.h>
using namespace std;
const int n=32;int L=14,M=8;
int pb[16],pt[16],B[n],X[n],Y[n],C[n],PY[16],S[16][16],g,Dom[n][16],Cost[n][16],N[n],targetT,tarB;
vector<int> yy[n];int unknown[16],munk,partial[16],elo[17][16],ehi[17][16];
long long Bn,domains,nodes,leaves,Yn,valid;int bestcost,limit=0,parentE;bool stop;const long long cap=75000000;
void fwt(int*a,int q){for(int k=1;k<q;k*=2)for(int j=0;j<q;j+=2*k)for(int m=0;m<k;m++){int x=a[j+m],y=a[j+m+k];a[j+m]=x+y;a[j+m+k]=x-y;}}
int cost(int x,int y,int k){int yn=__builtin_parity(k&g)?-y:y;int p=(x*x-4*((x&3)==2))*(yn-3)*(yn+1);assert(p>=0&&p%512==0);return p/512;}
bool tri(int a,int b,int c){int z[4]={46+a+b+c,46+a-b-c,46-a+b-c,46-a-b+c};return z[0]>=4*L&&z[1]>=0&&z[2]>=0&&z[3]>=0&&!(z[0]&3)&&!(z[1]&3)&&!(z[2]&3)&&!(z[3]&3);}
void assignY(int i,int used){
 if(used>=bestcost)return;
 for(int j=0;j<16;j++){
  int lo=partial[j]+elo[i][j],hi=partial[j]+ehi[i][j];
  if(j==0){int target=16*(pt[0]-2*targetT);if(lo>target||hi<target)return;}
  else if(lo>16*pt[j]||hi< -16*pt[j])return;
 }
 if(i==munk){
  Yn++;int gamma=0;
  for(int j=0;j<16;j++){
   int sum=16*pt[j]-partial[j];if(sum<0||sum%32)return;int minority=sum/32;if(minority>pt[j])return;
   int majority=pt[j]-minority;if(majority&1)gamma^=j;if(minority&1)gamma^=(j+16);
  }
  if(gamma!=g)return;valid++;bestcost=used;return;
 }
 int k=unknown[i];for(int y:yy[k]){
  for(int j=0;j<16;j++)partial[j]+=S[j][k-16]*y;
  assignY(i+1,used);
  for(int j=0;j<16;j++)partial[j]-=S[j][k-16]*y;
 }
}
void fillY(int used){
 if(used>=bestcost)return;
 fill(partial,partial+16,0);munk=0;
 for(int k=16;k<n;k++)if(!X[k])unknown[munk++]=k;else{
  int y=C[k]/X[k];for(int j=0;j<16;j++)partial[j]+=S[j][k-16]*y;
 }
 sort(unknown,unknown+munk,[](int a,int b){return yy[a].size()<yy[b].size();});
 fill(elo[munk],elo[munk]+16,0);fill(ehi[munk],ehi[munk]+16,0);
 for(int i=munk-1;i>=0;i--)for(int j=0;j<16;j++){
  int k=unknown[i],s=S[j][k-16],a=s*yy[k].front(),b=s*yy[k].back();
  elo[i][j]=elo[i+1][j]+min(a,b);ehi[i][j]=ehi[i+1][j]+max(a,b);
 }
 assignY(0,used);
}
void dfs(unsigned done,int used,int sum){
 if(stop||used>=bestcost)return;
 if(++nodes>cap){stop=true;return;}
 if(done==4294967295u){
  if(sum<16*(2*L-parentE)||sum>16*(parentE-2*M)||(sum-16*(2*L-parentE))%32)return;
  leaves++;int e[n];copy(C,C+n,e);fwt(e,n);
  for(int j=0;j<n;j++){if(e[j]<0||e[j]%n)return;e[j]/=n;}
  if(e[0]<L||e[16]<M)return;
  fillY(used);return;
 }
 int best=-1,bc=999,ops[16],oc[16],lower=used,lo=sum,hi=sum;
 for(int u=16;u<n;u++)if(!(done>>u&1)){
  int ok[16],cs[16],count=0,vmin=999,vlo=999,vhi=-999;
  for(int j=0;j<N[u];j++){
   int a=Dom[u][j],p=Cost[u][j];bool fine=used+p<bestcost&&used+p<=limit;
   if(fine)for(int v=16;v<n;v++)if(done>>v&1){if(!tri(a,C[v],C[u^v])){fine=false;break;}}
   if(fine){ok[count]=a;cs[count++]=p;vmin=min(vmin,p);vlo=min(vlo,a);vhi=max(vhi,a);}
  }
  if(!count)return;lower+=vmin;lo+=vlo;hi+=vhi;if(lower>=bestcost||lower>limit)return;
  if(count<bc){best=u;bc=count;copy(ok,ok+count,ops);copy(cs,cs+count,oc);}
 }
 if(hi<16*(2*L-parentE)||lo>16*(parentE-2*M))return;
 for(int j=0;j<bc;j++){C[best]=ops[j];dfs(done|(1u<<best),used+oc[j],sum+C[best]);}
}
void checkB(){
 Bn++;copy(B,B+n,X);fwt(X,n);C[0]=46;for(int j=1;j<16;j++)C[j]=X[j]*PY[j];
 bool ok=true;int minimum=0;
 for(int k=16;k<n;k++){
  N[k]=0;yy[k].clear();int best=999;
  for(int y=-13+abs(X[k]);y<=13-abs(X[k]);y++){
   if((y&1)==0||X[k]*y<2*L-46||X[k]*y>46)continue;
   if(((__builtin_parity(k&g)?-y:y)&3)!=3)continue;
   int p=cost(X[k],y,k);if(p>limit||p>=bestcost)continue;
   yy[k].push_back(y);best=min(best,p);
   if(X[k]||!N[k]){Dom[k][N[k]]=X[k]*y;Cost[k][N[k]++]=p;}
  }
  if(!N[k]||(minimum+=best)>limit||minimum>=bestcost){ok=false;break;}
 }
 if(ok){domains++;dfs(65535,0,0);}
}
void gen(int i){
 if(stop||bestcost==0)return;
 if(i==16){checkB();return;}
 for(int a=0;a<=pb[i];a++){B[i]=pb[i]-a;B[i+16]=a;gen(i+1);}
}
int main(){
 int id,gg,parentcost;while(cin>>id>>gg>>parentcost>>parentE){
  for(int &v:pb)cin>>v;for(int &v:pt)cin>>v;
  copy(pt,pt+16,PY);fwt(PY,16);for(int j=0;j<16;j++)for(int k=0;k<16;k++)S[j][k]=__builtin_parity(j&k)?-1:1;
  limit=6-parentcost;
  for(int bit: {0,1}){if(gg&&bit)continue;g=gg+16*bit;
   for(int a=0;a<=pb[0]-6;a++)for(int b=0;b<=pt[0]-6;b++){
    L=(a==1?13:14);M=(a==1?9:8);Bn=domains=nodes=leaves=Yn=valid=0;stop=false;bestcost=limit+1;B[16]=2+a;B[0]=pb[0]-B[16];targetT=2+b;
    auto s=chrono::steady_clock::now();gen(1);
    cout<<id<<" bit "<<bit<<" row "<<a<<","<<b<<" cost "<<bestcost<<" cap "<<stop<<" B "<<Bn<<" nodes "<<nodes<<" inverses "<<Yn<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-s).count()<<endl;
   }
  }
 }
}
