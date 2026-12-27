// Refine six-dependent-point subspace in rank5 X7, using known parent quotient and shared slack ≤8.
#include <bits/stdc++.h>
using namespace std;
const int n=32,L=23;
int pb[16]={7,0,0,0,0,0,0,3,1,1,1,1,1,1,1,1},pt[16]={7,2,2,2,2,2,2,0,1,1,1,2,1,2,2,2};
int B[n],X[n],Y[n],T[n],C[n],PY[16],g,Dom[n][16],Cost[n][16],N[n];
vector<int> yy[n];
long long Bn=0,domains=0,nodes=0,leaves=0,Yn=0,valid=0;int mincost=999;bool stop=false;
const long long cap=60000000;
void fwt(int*a,int q){for(int k=1;k<q;k*=2)for(int j=0;j<q;j+=2*k)for(int m=0;m<k;m++){int x=a[j+m],y=a[j+m+k];a[j+m]=x+y;a[j+m+k]=x-y;}}
int cost(int x,int y,int k){int yn=__builtin_parity(k&g)?-y:y;int p=(x*x-4*((x&3)==2))*(yn-3)*(yn+1);assert(p>=0&&p%512==0);return p/512;}
bool tri(int a,int b,int c){
 int z[4]={46+a+b+c,46+a-b-c,46-a+b-c,46-a-b+c};
 return z[0]>=4*L&&z[1]>=0&&z[2]>=0&&z[3]>=0&&!(z[0]&3)&&!(z[1]&3)&&!(z[2]&3)&&!(z[3]&3);
}
void fillY(int i,int used){
 if(i==n){
  Yn++;copy(Y,Y+n,T);fwt(T,n);
  for(int j=0;j<n;j++){if(T[j]<0||T[j]%n)return;T[j]/=n;}
  if(T[0]!=6||T[16]!=1)return;
  for(int j=0;j<16;j++)if(T[j]+T[j+16]!=pt[j])return;
  int cg=0;for(int j=0;j<n;j++)if(T[j]&1)cg^=j;if(cg!=g)return;
  int ee=0;for(int j=0;j<n;j++)ee+=B[j]*T[j];cout<<"root excess "<<ee-16<<" newcost "<<used<<" gamma "<<g<<" Bgamma "<<B[g]<<" Tgamma "<<T[g]<<"\n";cout<<"Q "<<g<<" "<<used<<" B ";for(int j=0;j<n;j++)cout<<B[j]<<",";cout<<" T ";for(int j=0;j<n;j++)cout<<T[j]<<",";cout<<"\n";valid++;mincost=min(mincost,used);return;
 }
 if(X[i]){Y[i]=C[i]/X[i];fillY(i+1,used);return;}
 for(int y:yy[i]){Y[i]=y;fillY(i+1,used);}
}
void dfs(unsigned done,int used,int sum){
 if(stop)return;
 if(++nodes>cap){stop=true;return;}
 if(done==4294967295u){
  if(sum<272||sum>368||(sum-272)%32)return;
  leaves++;int e[n];copy(C,C+n,e);fwt(e,n);
  for(int j=0;j<n;j++){if(e[j]<0||e[j]%n)return;e[j]/=n;}
  if(e[0]<23||e[16]<3)return;
  copy(PY,PY+16,Y);fillY(16,used);return;
 }
 int best=-1,bc=999,ops[16],oc[16],lower=used,lo=sum,hi=sum;
 for(int u=16;u<n;u++)if(!(done>>u&1)){
  int ok[16],cs[16],count=0,vmin=999,vlo=999,vhi=-999;
  for(int j=0;j<N[u];j++){
   int a=Dom[u][j],p=Cost[u][j];bool fine=used+p<=40;
   if(fine)for(int v=16;v<n;v++)if(done>>v&1){if(!tri(a,C[v],C[u^v])){fine=false;break;}}
   if(fine){ok[count]=a;cs[count++]=p;vmin=min(vmin,p);vlo=min(vlo,a);vhi=max(vhi,a);}
  }
  if(!count)return;lower+=vmin;lo+=vlo;hi+=vhi;if(lower>40)return;
  if(count<bc){best=u;bc=count;copy(ok,ok+count,ops);copy(cs,cs+count,oc);}
 }
 if(hi<272||lo>368)return;
 for(int j=0;j<bc;j++){C[best]=ops[j];dfs(done|(1u<<best),used+oc[j],sum+C[best]);}
}
void checkB(){
 Bn++;copy(B,B+n,X);fwt(X,n);C[0]=46;for(int j=1;j<16;j++)C[j]=X[j]*PY[j];
 for(int gg:{7,23}){g=gg;bool ok=true;int minimum=0;
  for(int k=16;k<n;k++){
   N[k]=0;yy[k].clear();int best=999;
   for(int y=-13+abs(X[k]);y<=13-abs(X[k]);y++){
    if((y&1)==0||X[k]*y<2*L-46||X[k]*y>46)continue;
    if(((__builtin_parity(k&g)?-y:y)&3)!=3)continue;
    int p=cost(X[k],y,k);if(p>40)continue;
    yy[k].push_back(y);best=min(best,p);
    if(X[k]||!N[k]){Dom[k][N[k]]=X[k]*y;Cost[k][N[k]++]=p;}
   }
   if(!N[k]||(minimum+=best)>40){ok=false;break;}
  }
  if(ok){domains++;dfs(65535,0,0);}
 }
}
void gen(int i){
 if(stop)return;
 if(i==16){checkB();return;}
 for(int a=0;a<=pb[i];a++){B[i]=pb[i]-a;B[i+16]=a;gen(i+1);}
}
int main(){
 copy(pt,pt+16,PY);fwt(PY,16);B[0]=6;B[16]=1;
 auto s=chrono::steady_clock::now();gen(1);
 cout<<"B "<<Bn<<" domains "<<domains<<" nodes "<<nodes<<" leaves "<<leaves<<" T "<<Yn<<" valid "<<valid<<" min new cost "<<mincost<<" cap "<<stop<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-s).count()<<"\n";
}
