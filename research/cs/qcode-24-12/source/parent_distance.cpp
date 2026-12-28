#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
const U mask=0x555555555555ULL;
U mul2(U x){return ((x&mask)<<1)^((x>>1)&mask)^((x&~mask));} // omega * (a+b omega) = b + (a+b)omega
int wt(U x){return __builtin_popcountll((x|(x>>1))&mask);}
int main(int argc,char**argv){ifstream in(argv[1]);int id,type,a8;while(in>>id>>type>>a8){U G[12],g[12][4];for(int i=0;i<12;i++){string s;in>>s;G[i]=0;for(int j=0;j<24;j++)G[i]|=U(s[j]-'0')<<(2*j);g[i][0]=0;g[i][1]=G[i];g[i][2]=mul2(G[i]);g[i][3]=G[i]^g[i][2];}
 U x=0;int old[12]={};int m=24;uint64_t cnt8=0;bool reject=false;for(uint32_t c=1;c<(1u<<24);c++){int j=__builtin_ctz(c)/2;int v=(old[j]+1)&3;x^=g[j][old[j]]^g[j][v];old[j]=v;int w=wt(x);m=min(m,w);cnt8+=w==8;if(w<8){reject=true;break;}}
 if(!reject)cout<<id<<' '<<type<<' '<<m<<' '<<cnt8<<' '<<a8<<endl;}
}
