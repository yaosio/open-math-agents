#include<bits/stdc++.h>
using namespace std;using I=long long;
const int K=16,M=64;int typ,mask,d[K],b[K],f0[K],capD,kpop,dd[K],extra[K],P[K],R[K],qv[K],order[K-1],maxK,maxnodes;I nodes=0,cut=0,spectral=0,leaves=0,whole=0,small=0,remain=0,orbits=0;bool stopped=false;
struct Bnd{I lo=1LL<<60,hi=-(1LL<<60);};Bnd T[3][33][230];vector<int> J;
int chi(int u,int h){return 1-2*(__builtin_popcount(u&h)&1);}
int q(int u){return ((u&1)*bool(u&2))^(((u>>2)&1)*bool(u&8))^(typ==1?(__builtin_popcount(u&3)&1):0);}
void add(int a,int s,int n,I e){if(s%M||n%M||abs(s/M)>16||n/M>=230)return;auto &x=T[a][16+s/M][n/M];x.lo=min(x.lo,e);x.hi=max(x.hi,e);}
void tables(){
 for(int i=0;i<M;i++)for(int j=0;j<M-i;j++){int k=M-1-i-j;add(0,49+i-7*j+9*k,2401+i+49*j+81*k,5764801LL+i+2401LL*j+6561LL*k);}
 for(int i=0;i<=M;i++)for(int j=0;j<=M-i;j++){int k=M-i-j;add(1,i-7*j+9*k,i+49*j+81*k,i+2401LL*j+6561LL*k);}
 for(int i=0;i<=M;i++)for(int j=0;j<=M-i;j++)for(int k=0;k<=M-i-j;k++){int l=M-i-j-k;add(2,-11*i-3*j+5*k+13*l,121*i+9*j+25*k+169*l,14641LL*i+81LL*j+625LL*k+28561LL*l);}
}
struct SJ{int J,u,P,R,kp,km;};vector<SJ> special;
vector<pair<int,bool>> updates[K];
void init_special(){
 special.clear();for(auto&v:updates)v.clear();
 for(int v=1;v<K;v++)if(!q(v)){
  int J=0;for(int h=0;h<K;h++)if(chi(v,h)>0)J|=1<<h;
  for(int u=1;u<K;u++)if(u<(u^v)&&q(u)&&q(u^v)){
   SJ x{J,u,0,0,0,0};
   for(int h=0;h<K;h++)if(J>>h&1){
    if(chi(u,h)>0){x.kp+=b[h];if(h)x.P+=d[h];}
    else{x.km+=b[h];x.R+=d[h];}
    if(h)updates[h].emplace_back(special.size(),chi(u,h)>0);
   }
   special.push_back(x);
  }
 }
}
I hlo[K],hhi[K],norms2[K];
void check(int D){
 leaves++;
 for(int u=0;u<K;u++){int n=49+2*(P[u]-R[u]);if(n<0||n>=230)return;norms2[u]=n;auto x=T[u==0?0:qv[u]?2:1][f0[u]+16][n];if(x.lo==1LL<<60)return;hlo[u]=x.lo;hhi[u]=x.hi;}
 spectral++;
 I rhs=hhi[0]-M*norms2[0]*norms2[0]-8LL*K*M*(1176-D)+4LL*K*K*M*(M-1);
 I s=0;for(int u=1;u<K;u++){I v=hlo[u]-M*norms2[u]*norms2[u];if(v>rhs){whole++;return;}s+=v;}if(s>(K-1)*rhs){whole++;return;}
 for(int Z:J){
  int sz=__builtin_popcount((unsigned)Z),MQ=1024/sz,DJ=0,ann=0;
  for(int h=1;h<K;h++)if(Z>>h&1)DJ+=d[h];
  for(int u=0;u<K;u++){bool ok=true;for(int h=1;h<K;h++)if((Z>>h&1)&&chi(u,h)<0){ok=false;break;}if(ok)ann|=1<<u;}
  I n0=49+2*DJ,H0=0;for(int u=0;u<K;u++)if(ann>>u&1)H0+=hhi[u];
  I rhs=H0-MQ*n0*n0-8LL*sz*MQ*(1176-DJ)+4LL*sz*sz*MQ*(MQ-1),sv=0;
  int seen=ann;for(int u=1;u<K;u++)if(!(seen>>u&1)){
   I n=49,H=0;for(int h=1;h<K;h++)if(Z>>h&1)n+=2*chi(u,h)*d[h];
   for(int v=0;v<K;v++)if(ann>>v&1){seen|=1<<(u^v);H+=hlo[u^v];}
   I val=H-MQ*n*n;if(val>rhs){small++;return;}sv+=val;
  }
  if(sv>(sz-1)*rhs){small++;return;}
 }
 remain++;if(remain<=5){cout<<"survivor mask="<<mask<<" d=";for(int h=1;h<K;h++)cout<<d[h]<<",";cout<<"\n";}
}
bool prune(int left){
 for(int u=1;u<K;u++)if(qv[u]){
  int plus=(kpop+f0[u])/2,minus=kpop-plus;
  // lower bound on a=# +13 from remaining Fourier feasibility. P,R only increase,
  // and P−R can decrease by no more than left.
  int amin=max(0,(2*(P[u]-R[u]-left)+6*f0[u]-6+2)/3);
  I G=4LL*(P[u]-7)*(R[u]-2)-128-72*plus+12*minus+48*amin;
  if(G>0)return true;
 }
 for(auto x:special){
  int a=max(0,(4*(x.P-x.R-left)+12*(x.kp-x.km)-12+2)/3);
  I G=4LL*(x.P-3)*x.R+8*x.P+32-72*x.kp+12*x.km+24*a;
  if(G>0)return true;
 }
 return false;
}
void dfs(int i,int D){
 if(++nodes>maxnodes){stopped=true;return;}
 if(prune(capD-D)){cut++;return;}
 if(i==K-1){check(D);return;}
 int h=order[i],v=d[h];
 for(int add=0;add<=min(10-v,capD-D);add++){
  d[h]=v+add;
  if(add){for(int u=0;u<K;u++)(chi(u,h)>0?P[u]:R[u])++;for(auto [i,z]:updates[h])(z?special[i].P:special[i].R)++;}
  dfs(i+1,D+add);
  if(stopped)break;
 }
 int a=d[h]-v;d[h]=v;for(int u=0;u<K;u++)(chi(u,h)>0?P[u]:R[u])-=a;for(auto [i,z]:updates[h])(z?special[i].P:special[i].R)-=a;
}
int main(int argc,char**argv){
 typ=atoi(argv[1]);maxK=atoi(argv[2]);maxnodes=atoi(argv[3]);for(int u=0;u<K;u++)qv[u]=q(u);
 tables();
 for(int Z=1;Z<(1<<K);Z+=2){int sz=__builtin_popcount((unsigned)Z);if(sz!=2&&sz!=4&&sz!=8)continue;bool ok=true;for(int a=0;a<K;a++)if(Z>>a&1)for(int b=0;b<K;b++)if(Z>>b&1&&!(Z>>(a^b)&1))ok=false;if(ok)J.push_back(Z);}
 // Exact origin orbit classification by the orthogonal group, acting contragrediently.
 vector<array<int,K>> G;array<int,4> c;
 for(c[0]=1;c[0]<K;c[0]++)for(c[1]=1;c[1]<K;c[1]++)for(c[2]=1;c[2]<K;c[2]++)for(c[3]=1;c[3]<K;c[3]++){
  int seen=0;bool ok=true;for(int u=0;u<K;u++){int a=0;for(int j=0;j<4;j++)if(u>>j&1)a^=c[j];if(seen>>a&1||q(u)!=q(a)){ok=false;break;}seen|=1<<a;}if(!ok)continue;
  array<int,K>g;for(int x=0;x<K;x++){g[x]=0;for(int j=0;j<4;j++)if(chi(x,c[j])<0)g[x]|=1<<j;}G.push_back(g);
 }
 vector<bool>seen(1<<K,false);auto start=chrono::steady_clock::now();for(int km=0;km<=maxK;km++){
  for(mask=0;mask<(1<<K);mask++)if(__builtin_popcount((unsigned)mask)==km&&!seen[mask]){
   for(auto g:G){int m=0;for(int h=0;h<K;h++)if(mask>>h&1)m|=1<<g[h];seen[m]=true;}
   kpop=km;capD=24+km;int D=0;for(int h=0;h<K;h++)b[h]=mask>>h&1;
   for(int h=1;h<K;h++){int x=0;for(int v=0;v<K;v++)if(v<(v^h))x+=b[v]*b[v^h];d[h]=max(1,x);D+=d[h];}
   if(D>capD)continue;orbits++;
   for(int u=0;u<K;u++){P[u]=R[u]=f0[u]=0;for(int h=0;h<K;h++){f0[u]+=chi(u,h)*b[h];if(h)(chi(u,h)>0?P[u]:R[u])+=d[h];}}
   for(int i=0;i<K-1;i++)order[i]=i+1;sort(order,order+K-1,[&](int x,int y){return d[x]<d[y];});
   init_special();dfs(0,D);if(stopped)break;
  }
  cerr<<"k "<<km<<" orbits "<<orbits<<" nodes "<<nodes<<" cuts "<<cut<<" leaves "<<leaves<<" spec "<<spectral<<" full "<<whole<<" small "<<small<<" remain "<<remain<<" stop "<<stopped<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
  if(stopped)break;
 }
}
