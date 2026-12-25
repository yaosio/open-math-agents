#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){unsigned G[6][10]{};for(int e=0;e<6;e++){int i=e/2,s=e&1,ps[2],k=0;for(int j=0;j<3;j++)if(j!=i)ps[k++]=j;
 for(int z=0;z<10;z++)for(int x=0;x<8;x++){if((x>>i&1)==s)continue;bool en=z==9;int w=z;for(int j=0;j<2;j++){int q=w%3;w/=3;if(q&&int(x>>ps[j]&1)==q-1)en=true;}if(en)G[e][z]|=1<<x;}}
 U total=0,non=0,raw=0;for(int z=0;z<1000000;z++){int t=z,a[6];unsigned g[6];for(int i=0;i<6;i++){a[i]=t%10;t/=10;g[i]=G[i][a[i]];}
 auto close=[&](int s,bool rev){unsigned fr=1<<s,seen=fr;while(fr){unsigned q=0;for(int i=0;i<3;i++){int sh=1<<i;if(!rev)q|=((fr&g[2*i])>>sh)|((fr&g[2*i+1])<<sh);else q|=((fr<<sh)&g[2*i])|((fr>>sh)&g[2*i+1]);}fr=q&~seen;seen|=fr;}return seen;};
 bool all=true,strong=true;for(int s=0;s<8;s++)for(int r=0;r<2;r++){auto h=close(s,r);strong&=h==255;for(int i=0;i<3;i++){unsigned m=0;for(int x=0;x<8;x++)if(x>>i&1)m|=1<<x;if(!(h&m)||!(h&(~m&255)))all=false;}}
 if(all){total++;if(!strong){non++;if(non<=5){cout<<"counterexample "<<z;for(int i:a)cout<<" "<<i;cout<<"\n";}}}}
 cout<<"all literals reachable from every start "<<total<<" nonstrong "<<non<<"\n";}
