// Uniform labeled Boolean transition graphs: 730 independent guard functions
// per effect row. Strong induced 6-core is a rigorous individual exclusion.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;
U T[12],G[7][12][730];int source[7][12];W fullT[14],fullG[14][730];
U step(U f,U const*g,bool r){U z=0;for(int i=0;i<6;i++){int k=1<<i;if(!r)z|=((f&g[2*i])>>k)|((f&g[2*i+1])<<k);else z|=((f<<k)&g[2*i])|((f>>k)&g[2*i+1]);}return z;}
bool strong(U const*g){for(int r=0;r<2;r++){U f=1,s=1;while((f=step(f,g,r)&~s))s|=f;if(s!=~U(0))return false;}return true;}
W step7(W f,W const*g){W z=0;for(int i=0;i<7;i++){int sh=1<<i;z|=((f&g[2*i])>>sh)|((f&g[2*i+1])<<sh);}return z;}
int ecc(W const*g,int x){W f=W(1)<<x,s=f;int d=0;while((f=step7(f,g)&~s)){s|=f;d++;}return d;}
int main(int argc,char**argv){long long N=argc>1?atoll(argv[1]):1000000;for(int p=0;p<12;p++)for(int x=0;x<64;x++)if((x>>(p/2)&1)==p%2)T[p]|=U(1)<<x;
 for(int p=0;p<14;p++)for(int x=0;x<128;x++)if((x>>(p/2)&1)==p%2)fullT[p]|=W(1)<<x;
 for(int e=0;e<14;e++)for(int z=0;z<730;z++){W q=0;int t=z;for(int i=0;i<7;i++)if(i!=e/2){int a=t%3;t/=3;if(a)q|=fullT[2*i+a-1];}fullG[e][z]=(z==729?~W(0):q)&fullT[e^1];}
 for(int v=0;v<7;v++)for(int e=0;e<12;e++){int i=e/2,s=e&1,I=i+(i>=v);source[v][e]=2*I+s;for(int z=0;z<730;z++){U q=0;int t=z;for(int J=0;J<7;J++)if(J!=I){int a=t%3;t/=3;if(a&&J!=v)q|=T[2*(J-(J>v))+a-1];}G[v][e][z]=(z==729?~U(0):q)&T[e^1];}}
 mt19937_64 rng(912155);uniform_int_distribution<int>pick(0,729);long long fail[3]{},empty[3]{};int maxd[3]{};int w[3]={1,3,5};auto t0=chrono::steady_clock::now();
 auto distance=[&](W const*g,int s,int t,int cap){W f=W(1)<<s,seen=f;int d=0;while(f&&d<=cap){if(f>>t&1)return d;f=step7(f,g)&~seen;seen|=f;d++;}return 255;};
 for(long long j=0;j<N;j++){int c[14];W g[14];for(int e=0;e<14;e++){c[e]=pick(rng);g[e]=fullG[e][c[e]];}
  bool bad=false,unreachable=false;int u=0;
  for(int i=0,at=0;i<5;i++){if(!g[2*i+1])unreachable=true;int v=u^(1<<i);if(!bad&&distance(g,u,v,9)==255)bad=true;u=v;
   if(i+1==w[at]){if(unreachable)empty[at]++;else if(bad){fail[at]++;int d=distance(g,0,v,127);if(d!=255)maxd[at]=max(maxd[at],d);}at++;}
  }
 }
 for(int i=0;i<3;i++)cout<<"goal "<<w[i]<<" samples "<<N<<" empty "<<empty[i]<<" failed actual <=9 repairs "<<fail[i]<<" max residual "<<maxd[i]<<endl;cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
