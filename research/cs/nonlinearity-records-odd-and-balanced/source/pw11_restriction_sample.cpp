#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <random>
using namespace std;
int main(int argc,char**argv){int samples=argc>1?atoi(argv[1]):100000;FILE*f=fopen("results/pw15_field_spectrum.txt","r");int n,rep[11],W[32768];assert(fscanf(f,"%d",&n)==1);for(int&a:rep)assert(fscanf(f,"%d",&a)==1);mt19937 rng(2026);for(int s=0;s<n;s++){for(int&w:W)assert(fscanf(f,"%d",&w)==1);int best=32768;long long rows=0;for(int k=0;k<samples;k++){int v[4]={rep[rng()%11]},K[16]={0,v[0]};for(int i=1;i<4;i++){do{v[i]=rng()%32768;}while(find(K,K+(1<<i),v[i])!=K+(1<<i));for(int j=0;j<(1<<i);j++)K[j+(1<<i)]=K[j]^v[i];}int mx[16]={};unsigned ok=65535;for(int x=0;x<32768&&ok;x++){int z[16];for(int i=0;i<16;i++)z[i]=W[x^K[i]];for(int t=1;t<16;t*=2)for(int jj=0;jj<16;jj+=2*t)for(int j=jj;j<jj+t;j++){int a=z[j],b=z[j+t];z[j]=a+b;z[j+t]=a-b;}for(int j=0;j<16;j++)if(ok>>j&1){mx[j]=max(mx[j],abs(z[j])/16);if(mx[j]>=best)ok&=~(1u<<j);}++rows;}if(ok){int m=32768,which=-1;for(int j=0;j<16;j++)if(ok>>j&1&&mx[j]<m)m=mx[j],which=j;best=m;printf("seed %d best %d sample %d basis %d %d %d %d char %d\n",s,best,k,v[0],v[1],v[2],v[3],which);fflush(stdout);}}printf("seed%d %d samples rows %lld best %d\n",s,samples,rows,best);}}
