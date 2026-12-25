// Literal-complete SCC of a 2- or 3-bit independent core containing start=0
// and goal-local g. Exact minimal edge-mask patterns per g.
#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){int n=argc>1?atoi(argv[1]):3,N=1<<n,R=1;for(int i=1;i<n;i++)R*=3;R++;int E=2*n,Z=1,pw[6];for(int i=0;i<E;i++){pw[i]=Z;Z*=R;}
 unsigned G[6][10]{},T[3]{};for(int i=0;i<n;i++)for(int x=0;x<N;x++)if(x>>i&1)T[i]|=1<<x;
 for(int e=0;e<E;e++){int i=e/2,s=e&1;for(int z=0;z<R;z++)for(int x=0;x<N;x++){if((x>>i&1)==s)continue;bool en=z==R-1;int w=z;for(int j=0;j<n;j++)if(j!=i){int q=w%3;w/=3;if(q&&int(x>>j&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<uint8_t>valid(Z);int total[8]{},minc[8]{};
 for(int z=0;z<Z;z++){int t=z;unsigned g[6];for(int i=0;i<E;i++){g[i]=G[i][t%R];t/=R;}auto close=[&](int source,bool rev){unsigned fr=1<<source,seen=fr;while(fr){unsigned q=0;for(int i=0;i<n;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};unsigned candidates=close(0,false),good=0;while(candidates){int u=__builtin_ctz(candidates);unsigned f=close(u,false),C=f&close(u,true);candidates&=~C;bool ok=true;for(int i=0;i<n;i++)if(!(C&T[i])||!(C&~T[i]))ok=false;if(ok)good|=f;}valid[z]=good;for(int g=0;g<N;g++)total[g]+=good>>g&1;}
 ofstream f("controlled-corridor-minimal-"+to_string(n)+".txt");
 for(int z=0;z<Z;z++)if(valid[z]){int t=z,a[6];unsigned C=valid[z];for(int e=0;e<E;e++){a[e]=t%R;t/=R;for(int d=0;d<R;d++)if(d!=a[e]&&(G[e][d]&G[e][a[e]])==G[e][d])C&=~valid[z+(d-a[e])*pw[e]];}
 if(C){f<<z<<" "<<C;for(int e=0;e<E;e++)f<<" "<<a[e];f<<"\n";for(int g=0;g<N;g++)minc[g]+=C>>g&1;}}
 for(int g=0;g<N;g++)cout<<"goal "<<g<<" local graphs "<<total[g]<<"/"<<Z<<" minimal forbidden "<<minc[g]<<"\n";
}
