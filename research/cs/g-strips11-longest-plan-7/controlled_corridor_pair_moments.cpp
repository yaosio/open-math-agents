// Literal-complete SCC of a 2- or 3-bit independent core containing start=0
// and goal-local g. Exact minimal edge-mask patterns per g.
#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){int n=argc>1?atoi(argv[1]):3,N=1<<n,R=1;for(int i=1;i<n;i++)R*=3;R++;int E=2*n,Z=1,pw[6];for(int i=0;i<E;i++){pw[i]=Z;Z*=R;}
 unsigned G[6][10]{},T[3]{};for(int i=0;i<n;i++)for(int x=0;x<N;x++)if(x>>i&1)T[i]|=1<<x;
 for(int e=0;e<E;e++){int i=e/2,s=e&1;for(int z=0;z<R;z++)for(int x=0;x<N;x++){if((x>>i&1)==s)continue;bool en=z==R-1;int w=z;for(int j=0;j<n;j++)if(j!=i){int q=w%3;w/=3;if(q&&int(x>>j&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<uint8_t>valid(Z);int total[8]{},minc[8]{};
 for(int z=0;z<Z;z++){int t=z;unsigned g[6];for(int i=0;i<E;i++){g[i]=G[i][t%R];t/=R;}auto close=[&](int source,bool rev){unsigned fr=1<<source,seen=fr;while(fr){unsigned q=0;for(int i=0;i<n;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};unsigned candidates=close(0,false),good=0;while(candidates){int u=__builtin_ctz(candidates);unsigned f=close(u,false),C=f&close(u,true);candidates&=~C;bool ok=true;for(int i=0;i<n;i++)if(!(C&T[i])||!(C&~T[i]))ok=false;if(ok)good|=f;}valid[z]=good;for(int g=0;g<N;g++)total[g]+=good>>g&1;}
 assert(n==2);using U=uint64_t;struct M{U n=0,s=0,q=0;};auto mult=[](M a,M b)->M{return {a.n*b.n,a.s*b.n+a.n*b.s,a.q*b.n+2*a.s*b.s+a.n*b.q};};auto add=[](M&a,M b){a.n+=b.n;a.s+=b.s;a.q+=b.q;};M w[4];for(int z=0;z<3;z++){int r=z!=0;w[z]={243,U(243*r+810),U(243*r*r+1620*r+2970)};}w[3]={1,7,49};static M c1[4][16],c2[4][256];
 for(int z=0;z<Z;z++){int a=z/16%4,b=z/64;M m=mult(w[a],w[b]);for(int g=0;g<4;g++)if(valid[z]>>g&1){add(c1[g][z%16],m);c2[g][z]={1,0,0};}}
 ofstream f("controlled-corridor-pair-moments.bin",ios::binary);f.write((char*)c1,sizeof(c1));f.write((char*)c2,sizeof(c2));for(int g=0;g<4;g++)cout<<"pair goal "<<g<<" exact local corridor count "<<total[g]<<endl;}
