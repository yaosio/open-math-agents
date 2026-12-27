#include <bits/stdc++.h>
using namespace std;using L=long long;
int d[8],B[8],f0[8],bpop,mask;
L loH[8],hiH[8],norms[8];
long long leaves=0,spectral=0,rootfail=0,subfail=0,remain=0; map<pair<int,int>,long long> why;
vector<vector<int>> subspaces;
int chi(int u,int h){return __builtin_parity(u&h)?-1:1;}
int q(int u){return ((u&1)&& (u&2))^bool(u&4);}
bool setH(int u,L r,L t){
 int M=128,b,diff;L a,c;
 if(!q(u)){
  b=(M*r-(u==0?2304:0))/64;
  diff=(M*t-(u==0?48:0))/8;
  if(b<0 || b>(u==0?127:128)||abs(diff)>b||(b+diff)%2)return false;
  L pos=(b+diff)/2,neg=b-pos;
  loH[u]=hiH[u]=(u==0?5764801:0)+(u==0?127:128)-b+6561*pos+2401*neg;
 }else{
  b=r-16;
  if(b<0||b>M)return false;
  L x=16*t+2*b-64;
  L low=max(0LL,(x+2)/3), high=min((L)b,(64+16*t+b)/3);
  if(64+16*t+b<0 ||low>high)return false;
  loH[u]=12288*low+15104LL*b+8704*t+45184;
  hiH[u]=12288*high+15104LL*b+8704*t+45184;
 }
 return true;
}
void test(int D){
 leaves++;
 for(int u=0;u<8;u++){
  L n=49;for(int h=1;h<8;h++)n+=2*chi(u,h)*d[h];
  norms[u]=n;
  if(!setH(u,n-2*f0[u]+1,f0[u]-1))return;
 }
 spectral++;
 L r=hiH[0]-128*norms[0]*norms[0]-64*128*(1176-D)+256*128*127;
 L s=0;for(int u=1;u<8;u++){L v=loH[u]-128*norms[u]*norms[u];s+=v;if(v>r){rootfail++;return;}}if(s>7*r){rootfail++;return;}
 // Each smaller kernel also requires every lifted pair representation.
 for(auto &J:subspaces){
  int b=J.size(),M=1024/b;L D0=0;for(int h:J)D0+=d[h];
  int U=0;for(int u=0;u<8;u++){bool z=true;for(int h:J)if(chi(u,h)<0){z=false;break;}if(z)U|=1<<u;}
  L m0=49+2*D0,H0=0;for(int u=0;u<8;u++)if(U>>u&1)H0+=hiH[u];
  L rhs=H0-M*m0*m0-8*b*M*(1176-D0)+4*b*b*M*(M-1);
  int seen=U;L sum=0;
  for(int u=1;u<8;u++)if(!(seen>>u&1)){
   L mn=49;for(int h:J)mn+=2*chi(u,h)*d[h];
   L H=0;for(int v=0;v<8;v++)if(U>>v&1){seen|=1<<(u^v);H+=loH[u^v];}
   L val=H-M*mn*mn;sum+=val;if(val>rhs){subfail++;why[{b,u}]++;return;}
  }
  if(sum>(b-1)*rhs){subfail++;why[{b,0}]++;return;}
 }
 remain++;if(remain<=10){cout<<"remain mask "<<mask<<" d ";for(int h=1;h<8;h++)cout<<d[h]<<",";cout<<" r "<<r<<"\n";}
}
void rec(int h,int D,int cap){
 if(h==8){test(D);return;}
 for(int v=max(1,d[h]);v<=10 && D+v+7-h<=cap;v++){int old=d[h];d[h]=v;rec(h+1,D+v,cap);d[h]=old;}
}
int main(){
 for(int S=1;S<256;S+=2){int b=__builtin_popcount(S);if(b!=2&&b!=4)continue;bool ok=true;vector<int> J;for(int i=0;i<8;i++)if(S>>i&1)J.push_back(i);for(int a:J)for(int b:J)if(!(S>>(a^b)&1))ok=false;if(ok)subspaces.push_back(J);}
 auto start=chrono::steady_clock::now();
 for(mask=0;mask<256;mask++){
  for(int h=0;h<8;h++)B[h]=mask>>h&1;bpop=__builtin_popcount(mask);
  for(int u=0;u<8;u++){f0[u]=0;for(int h=0;h<8;h++)f0[u]+=chi(u,h)*B[h];}
  for(int h=1;h<8;h++){d[h]=0;for(int v=0;v<8;v++)if(v<(v^h))d[h]+=B[v]*B[v^h];}
  rec(1,0,15+bpop);
 }
 for(auto [k,v]:why)cout<<"excluded kernel size "<<k.first<<" witness "<<k.second<<" count "<<v<<"\n";
 cout<<"leaves "<<leaves<<" spectral "<<spectral<<" full-kernel excluded "<<rootfail<<" smaller-kernel excluded "<<subfail<<" remain "<<remain<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
