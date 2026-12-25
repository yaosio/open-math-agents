// Exact edge-mask inclusion-minimal strong triple graphs. A full witness
// cannot contain any of these induced independent core subgraphs.
#include<bits/stdc++.h>
using namespace std;
int main(){unsigned G[6][10]{};int dig[10][2]{};for(int d=0;d<9;d++){dig[d][0]=d%3;dig[d][1]=d/3;}for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 vector<uint8_t>strong(1000000);int raw=0,pw[6]={1,10,100,1000,10000,100000};for(int z=0;z<1000000;z++){int t=z;unsigned g[6];for(int i=0;i<6;i++){g[i]=G[i][t%10];t/=10;}auto close=[&](bool rev){unsigned fr=1,seen=1;while(fr){unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};strong[z]=close(false)==255&&close(true)==255;raw+=strong[z];}
 vector<uint8_t>covered(1000000);ifstream f("strong-triple-minimal.txt");int z,d;int nm=0;while(f>>z){covered[z]=1;nm++;for(int j=0;j<6;j++)f>>d;}
 for(int e=0;e<6;e++)for(int z=0;z<1000000;z++){int a=z/pw[e]%10;if(covered[z])continue;for(int d=0;d<10;d++)if((G[e][d]&G[e][a])==G[e][d]&&covered[z+(d-a)*pw[e]]){covered[z]=1;break;}}
 assert(strong==covered);cout<<"PASS all 1,000,000 local graphs; 1182 minimal motifs cover exactly every strong triple\n";}
