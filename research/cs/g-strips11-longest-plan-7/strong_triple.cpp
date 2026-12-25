#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){unsigned G[6][10]{};for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 U c1[100]{},c2[10000]{},tot=0,raw=0;
 for(int z=0;z<1000000;z++){int t=z,a[6],w[6];unsigned g[6];for(int i=0;i<6;i++){a[i]=t%10;t/=10;w[i]=a[i]==9?1:81;g[i]=G[i][a[i]];}
 auto close=[&](bool rev){unsigned fr=1,seen=1;while(fr){unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};
 if(close(false)!=255||close(true)!=255)continue;raw++;U rem=(U)w[4]*w[5];c2[z%10000]+=rem;rem*=w[2]*w[3];c1[z%100]+=rem;tot+=rem*w[0]*w[1];}
 cout<<"strong local graphs "<<raw<<"/1000000 weighted strong full guards "<<tot<<"/"<<(U)730*730*730*730*730*730<<"\n";ofstream f("strong-triple-table.txt");f<<tot<<"\n";for(U x:c1)f<<x<<" ";f<<"\n";for(U x:c2)f<<x<<" ";f<<"\n";
}
