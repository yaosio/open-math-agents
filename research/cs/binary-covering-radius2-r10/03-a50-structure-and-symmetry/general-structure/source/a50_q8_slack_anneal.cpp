#include<bits/stdc++.h>
using namespace std;
int P[50],C[256],W[256],cur,def,ex,wa;mt19937_64 rng(20261227);
int dh(int d,int n){return max(0,4-(d==0)-n);}
int xp(int d,int n){return max(0,n-(5-(d==0)));}
int wp(int w){return max(0,abs(w)-18)/2;}
void setup(){fill(C,C+256,0);fill(W,W+256,0);for(int i=0;i<50;i++)for(int j=0;j<i;j++)C[P[i]^P[j]]++;for(int u=1;u<256;u++)for(int x:P)W[u]+=__builtin_parity(u&x)?-1:1;def=ex=wa=0;for(int d=0;d<256;d++){def+=dh(d,C[d]);ex+=xp(d,C[d]);wa+=wp(W[d]);}cur=30*def+ex+30*wa;}
int mv(int i,int p,bool commit){int a=P[i];if(a==p)return 0;int dd=0,ee=0,ww=0;for(int j=0;j<50;j++)if(i!=j){int d=a^P[j],e=p^P[j];dd+=dh(d,C[d]-1)-dh(d,C[d]);ee+=xp(d,C[d]-1)-xp(d,C[d]);C[d]--;dd+=dh(e,C[e]+1)-dh(e,C[e]);ee+=xp(e,C[e]+1)-xp(e,C[e]);C[e]++;}
 for(int u=1;u<256;u++)if(__builtin_parity(u&(a^p))){int z=__builtin_parity(u&a)?2:-2;ww+=wp(W[u]+z)-wp(W[u]);if(commit)W[u]+=z;}
 if(commit){P[i]=p;def+=dd;ex+=ee;wa+=ww;cur+=30*dd+ee+30*ww;}
 else for(int j=0;j<50;j++)if(i!=j){C[a^P[j]]++;C[p^P[j]]--;}
 return 30*dd+ee+30*ww;}
int main(int argc,char**argv){int steps=atoi(argv[1]),limit=atoi(argv[2]),id=0,global=999;
 while(id<limit&&cin>>P[0]){for(int i=1;i<50;i++)cin>>P[i];setup();int best=999,bestP[50],last=0;int initial=cur;for(int t=0;t<steps;t++){
 if(!def&&!wa&&ex<best){best=ex;copy(P,P+50,bestP);last=t;if(ex<global){global=ex;cerr<<"best excess concentration "<<best<<" tight "<<(256-202+best)<<" seed "<<id<<" step "<<t<<endl;}}
 if(t-last>2000&&best<999){copy(bestP,bestP+50,P);setup();for(int j=0;j<3;j++)mv(6+rng()%44,rng()%256,true);last=t;}
 int d=-1,n=0;for(int v=0;v<256;v++)if((def?dh(v,C[v]):C[v]==4-(v==0))&&rng()%++n==0)d=v;
 int bi=6+rng()%44,bp=rng()%256,bv=mv(bi,bp,false);
 for(int j=0;j<12;j++){int i=6+rng()%44,p=d>=0?(P[rng()%50]^d):rng()%256;int v=mv(i,p,false);if(v<bv){bv=v;bi=i;bp=p;}}
 double T=2.5*(1.-double(t%4000)/4000.)+0.15;if(bv<=0||generate_canonical<double,53>(rng)<exp(-bv/T))mv(bi,bp,true);
 }
 if(best<999){cout<<"KEEP "<<id<<" excess "<<best<<" tight "<<(256-202+best)<<" ";for(int p:bestP)cout<<p<<",";cout<<endl;}cerr<<"seed "<<id++<<" initial "<<initial<<" best "<<best<<endl;
 }}
