#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std;
int main(){FILE*f=fopen("results/pw15_field_spectrum.txt","r");int ns,rep[11],W[32768];assert(fscanf(f,"%d",&ns)==1);for(int&a:rep)assert(fscanf(f,"%d",&a)==1);for(int j=0;j<ns;j++){for(int&w:W)assert(fscanf(f,"%d",&w)==1);long long sub=0,calls=0,surv=0;int maxsteps=0;for(int a:rep)for(int b=1;b<32768;b++)if(b!=a){++sub;unsigned ok=15;int steps=0;for(int x=0;x<32768&&ok;x++){int r=W[x],s=W[x^a],t=W[x^b],v=W[x^a^b];int z[4]={r+s+t+v,r-s+t-v,r+s-t-v,r-s-t+v};for(int k=0;k<4;k++)if(abs(z[k])>4*110)ok&=~(1u<<k);++steps;}calls+=steps;maxsteps=max(maxsteps,steps);if(ok){surv+=__builtin_popcount(ok);printf("SURV seed%d a%d b%d mask%d\n",j,a,b,ok);}}printf("seed %d normalized planes %lld all coset character tests %lld early rows %lld maxrows %d surviving %lld\n",j,sub,sub*4,calls,maxsteps,surv);}}
