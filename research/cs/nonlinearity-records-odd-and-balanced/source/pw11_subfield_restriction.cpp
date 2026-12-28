#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using namespace std;
int mul(int a,int b){int z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&32768)a^=32771;}return z;}
int powf(int a,int n){int z=1;while(n){if(n&1)z=mul(z,a);a=mul(a,a);n>>=1;}return z;}
int main(){FILE*f=fopen("results/pw15_field_spectrum.txt","r");int ns,rep[11],W[32768];assert(fscanf(f,"%d",&ns)==1);for(int&a:rep)assert(fscanf(f,"%d",&a)==1);int a8=powf(2,32767/7),V[8]={0,1};for(int i=2;i<8;i++)V[i]=mul(V[i-1],a8);for(int j=0;j<ns;j++){for(int&w:W)assert(fscanf(f,"%d",&w)==1);long long sub=0,calls=0,surv=0;int maxsteps=0;for(int a:rep){int Q[8];for(int i=0;i<8;i++)Q[i]=mul(a,V[i]);sort(Q,Q+8);bool seen[32768]={};for(int x:Q)seen[x]=1;for(int b=1;b<32768;b++)if(!seen[b]){for(int x:Q)seen[x^b]=1;++sub;int K[16]; // Need ordered F2^3 basis for transform, sorted field elements not necessarily additive index. Choose basis.
 int c=Q[1],d=0,e=0;for(int x:Q)if(x&&x!=c){d=x;break;}for(int x:Q)if(x&&x!=c&&x!=d&&x!=(c^d)){e=x;break;}assert(c&&d&&e);for(int i=0;i<16;i++)K[i]=(i&1?c:0)^(i&2?d:0)^(i&4?e:0)^(i&8?b:0);
 unsigned ok=65535;int steps=0;for(int x=0;x<32768&&ok;x++){int z[16];for(int i=0;i<16;i++)z[i]=W[x^K[i]];for(int t=1;t<16;t*=2)for(int ii=0;ii<16;ii+=2*t)for(int k=ii;k<ii+t;k++){int p=z[k],q=z[k+t];z[k]=p+q;z[k+t]=p-q;}for(int i=0;i<16;i++)if(abs(z[i])>16*60)ok&=~(1u<<i);++steps;}calls+=steps;maxsteps=max(maxsteps,steps);if(ok){surv+=__builtin_popcount(ok);printf("SURV seed%d a%d b%d mask%d\n",j,a,b,ok);}}}printf("seed %d normalized subfield-containing spaces %lld char tests %lld early rows %lld maxrows %d surviving %lld\n",j,sub,sub*16,calls,maxsteps,surv);}}
