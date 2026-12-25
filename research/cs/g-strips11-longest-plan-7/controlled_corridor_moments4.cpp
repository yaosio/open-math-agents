// Literal-complete SCC of a 2- or 3-bit independent core containing start=0
// and goal-local g. Exact minimal edge-mask patterns per g.
#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){int n=argc>1?atoi(argv[1]):3,N=1<<n,R=1;for(int i=1;i<n;i++)R*=3;R++;int E=2*n,Z=1,pw[6];for(int i=0;i<E;i++){pw[i]=Z;Z*=R;}
 unsigned G[6][10]{},T[3]{};for(int i=0;i<n;i++)for(int x=0;x<N;x++)if(x>>i&1)T[i]|=1<<x;
 for(int e=0;e<E;e++){int i=e/2,s=e&1;for(int z=0;z<R;z++)for(int x=0;x<N;x++){if((x>>i&1)==s)continue;bool en=z==R-1;int w=z;for(int j=0;j<n;j++)if(j!=i){int q=w%3;w/=3;if(q&&int(x>>j&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<uint8_t>valid(Z);int total[8]{},minc[8]{};using U=uint64_t;struct M{U a[5]{};};int B[5][5]={{1},{1,1},{1,2,1},{1,3,3,1},{1,4,6,4,1}};
 auto mult=[&](M a,M b)->M{M c;for(int j=0;j<5;j++)for(int k=0;k<=j;k++)c.a[j]+=U(B[j][k])*a.a[k]*b.a[j-k];return c;};
 auto add=[](M&a,M b){for(int j=0;j<5;j++)a.a[j]+=b.a[j];};
 M w[10];for(int z=0;z<9;z++){int r=(z%3!=0)+(z/3!=0);for(int j=0;j<=4;j++){U num=B[4][j]*(1<<j),x=1;for(int k=0;k<5;k++){w[z].a[k]+=num*x;x*=r+j;}}}U ppow=1;for(int k=0;k<5;k++){w[9].a[k]=ppow;ppow*=7;}
 static M c1[8][100],c2[8][10000];
 for(int z=0;z<Z;z++){int t=z;unsigned g[6];for(int i=0;i<E;i++){g[i]=G[i][t%R];t/=R;}auto close=[&](int source,bool rev){unsigned fr=1<<source,seen=fr;while(fr){unsigned q=0;for(int i=0;i<n;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};unsigned candidates=close(0,false),good=0;while(candidates){int u=__builtin_ctz(candidates);unsigned f=close(u,false),C=f&close(u,true);candidates&=~C;bool ok=true;for(int i=0;i<n;i++)if(!(C&T[i])||!(C&~T[i]))ok=false;if(ok)good|=f;}valid[z]=good;int t2=z;M a[6];for(int e=0;e<6;e++){a[e]=w[t2%10];t2/=10;}M r=mult(a[4],a[5]),s=mult(r,mult(a[2],a[3]));for(int g=0;g<N;g++)if(good>>g&1){total[g]++;add(c1[g][z%100],s);add(c2[g][z%10000],r);}}
 ofstream f("controlled-corridor-moments4.bin",ios::binary);f.write((char*)c1,sizeof(c1));f.write((char*)c2,sizeof(c2));cout<<"conditional moment tables saved\n";}
