// Exact product-first quotient enumeration with excess-triangle bounds; no floating point.
#include <bits/stdc++.h>
using namespace std;
int n=16,L,lim,B[16],X[16],Y[16],T[16],C[16],g,sgn[16][16],N[16],Dom[16][16],Cost[16][16],gval;
long long bn,bpass,roots,prodleaf,ytest,valid,nodes;bool stopped=false;
const long long cap=120000000;
map<tuple<int,int,int,int>,long long> prof;
vector<int> yy[16];
int mn[16],mx[16];
void fillY(int i){
 if(stopped)return;
 if(i==n){
  ytest++;
  copy(Y,Y+n,T);
  for(int k=1;k<n;k*=2)for(int j=0;j<n;j+=2*k)for(int m=0;m<k;m++){int a=T[j+m],b=T[j+m+k];T[j+m]=a+b;T[j+m+k]=a-b;}
  for(int j=0;j<n;j++){if(T[j]<0||T[j]%n)return;T[j]/=n;}
  if(T[0]<5||B[0]*T[0]>32+gval)return;
  int centroid=0;for(int j=0;j<n;j++)if(T[j]%2)centroid^=j;if(centroid!=g)return;
  int in=0;for(int i=0;i<n;i++)in+=B[i]*(B[i]-1)/2+T[i]*(T[i]-1)/2; if(in<38)return; for(int i=1;i<n;i++){int z=0;for(int j=0;j<n;j++)z+=B[j]*B[j^i]+T[j]*T[j^i];if(z<64)return;} int co=0;for(int j=1;j<n;j++){int yn=Y[j]*sgn[g][j];co+=(X[j]*X[j]-4*((X[j]&3)==2))*(yn-3)*(yn+1)/512;}cout<<"Q "<<B[0]<<" "<<T[0]<<" "<<gval<<" "<<g<<" cost "<<co<<" B ";for(int j=0;j<n;j++)cout<<B[j]<<",";cout<<" T ";for(int j=0;j<n;j++)cout<<T[j]<<",";cout<<endl;valid++;prof[{B[0],T[0],gval,g}]++;return;
 }
 if(X[i]){Y[i]=C[i]/X[i];fillY(i+1);return;}
 for(int y:yy[i]){Y[i]=y;fillY(i+1);}
}
bool tri(int a,int b,int c){
 int A=(46-a)/2,B=(46-b)/2,D=(46-c)/2,R=46-L;
 return abs(A-B)<=D&&D<=min(A+B,2*R-A-B);
}
void dfs(unsigned done,int sum,int used){
 if(stopped)return;
 if(++nodes>cap){stopped=true;return;}
 if(done==65535){
  prodleaf++;int e[16];copy(C,C+n,e);
  for(int k=1;k<n;k*=2)for(int j=0;j<n;j+=2*k)for(int m=0;m<k;m++){int a=e[j+m],b=e[j+m+k];e[j+m]=a+b;e[j+m+k]=a-b;}
  for(int j=0;j<n;j++){if(e[j]<0||e[j]%n)return;e[j]/=n;}
  if(e[0]<L||e[0]>46)return;gval=e[0];Y[0]=31;fillY(1);return;
 }
 int best=0,bc=999,ops[16],oc[16],upper=sum,lower=used,lowerE=sum;
 for(int u=1;u<n;u++)if(!(done>>u&1)){
  int ok[16],cost[16],count=0,vmax=-100,vmin=999,vminE=999;
  for(int j=0;j<N[u];j++){
   int a=Dom[u][j];bool fine=used+Cost[u][j]<=lim;
   for(int v=1;v<n;v++)if((done>>v&1)&& (done>>(u^v)&1)){
    if(!tri(a,C[v],C[u^v])){fine=false;break;}
   }
   if(fine){ok[count]=a;cost[count++]=Cost[u][j];vmax=max(vmax,a);vmin=min(vmin,Cost[u][j]);vminE=min(vminE,a);}
  }
  if(!count)return;upper+=vmax;lower+=vmin;lowerE+=vminE;if(lower>lim)return;
  if(count<bc){bc=count;best=u;copy(ok,ok+count,ops);copy(cost,cost+count,oc);}
 }
 if(upper<16*L||lowerE>16*46)return;
 for(int j=0;j<bc;j++){C[best]=ops[j];dfs(done|(1u<<best),sum+C[best],used+oc[j]);}
}
void genB(int i,int r){
 if(stopped)return;
 if(i==n-1){
  B[i]+=r;bn++;bool good=true;
  for(int k=2;k<n;k*=2)if(B[k]<B[k/2]){good=false;break;}
  if(good){
   copy(B,B+n,X);
   for(int k=1;k<n;k*=2)for(int j=0;j<n;j+=2*k)for(int m=0;m<k;m++){int a=X[j+m],b=X[j+m+k];X[j+m]=a+b;X[j+m+k]=a-b;}
   for(int j=1;j<n;j++)if(abs(X[j])>12){good=false;break;}
  }
  if(good){bpass++;
   for(g=0;g<n&&!stopped;g++){
    bool ok=true;
    for(int j=1;j<n;j++){
     N[j]=0;yy[j].clear();int x=X[j];
     for(int y=-13+abs(x);y<=13-abs(x);y++){
      if(x*y<2*L-46||x*y>46)continue;
      int yn=y*sgn[g][j];if((yn&3)!=3)continue;
      int p=(x*x-4*((x&3)==2))*(yn-3)*(yn+1);
      if(p%512||p<0||p/512>lim)continue;
      yy[j].push_back(y);
      if(x||N[j]==0){Dom[j][N[j]]=x*y;Cost[j][N[j]++]=p/512;}
     }
     if(!N[j]){ok=false;break;}
    }
    if(ok){roots++;C[0]=46;dfs(1,46,0);}
   }
  }
  B[i]-=r;return;
 }
 for(int j=0;j<=r&&!stopped;j++){B[i]+=j;genB(i+1,r-j);B[i]-=j;}
}
int main(){
 for(int slack:{32}){
  L=27;lim=slack;bn=bpass=roots=prodleaf=ytest=valid=nodes=0;stopped=false;prof.clear();fill(B,B+16,0);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)sgn[i][j]=__builtin_parity(i&j)?-1:1;
  for(int i=1;i<n;i*=2)B[i]=1;
  auto start=chrono::steady_clock::now();
  for(B[0]=5;B[0]<=14&&!stopped;B[0]++)genB(1,18-B[0]-4);
  cout<<"slack "<<lim<<" L "<<L<<" B "<<bn<<" Bpass "<<bpass<<" root "<<roots<<" nodes "<<nodes<<" product leaves "<<prodleaf<<" y "<<ytest<<" valid "<<valid<<" capped "<<stopped<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  for(auto [k,v]:prof){auto [b,t,e,g]=k;cout<<b<<" "<<t<<" "<<e<<" g "<<g<<" : "<<v<<"\n";}
 }
}
