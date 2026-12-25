// Independent direct queue BFS for twelve complete conditional rows
// (12 * 28^4 auxiliary choices). No packed distance arithmetic.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){U exp9[784],exp15[784];ifstream f("short-detour-twoaux-table.txt");for(int x=0;x<784;x++)f>>exp9[x]>>exp15[x];int w[28];for(int z=0;z<28;z++)w[z]=z==27?514:8;mt19937 rng(123);for(int it=0;it<12;it++){int j0=rng()%28,j1=rng()%28;U n9=0,n15=0;
 for(int z=0;z<28*28*28*28;z++){int a[6]={j0,j1},q=z;U wt=1;for(int e=2;e<6;e++){a[e]=q%28;q/=28;wt*=w[a[e]];}
  int d[2][8];for(int side=0;side<2;side++){fill(d[side],d[side]+8,99);d[side][0]=0;int Q[8],h=0,t=1;Q[0]=0;while(h<t){int u=Q[h++];for(int i=0;i<3;i++){int v=u^(1<<i),src=side?v:u,dst=side?u:v,e=2*i+(dst>>i&1),g=a[e],base=g%9;bool ok=g==27;int tbit=g/9;if(g!=27&&tbit&&tbit-1==side)ok=true;for(int j=0;j<3;j++)if(j!=i){int dig=base%3;base/=3;if(dig&&dig-1==(src>>j&1))ok=true;}if(ok&&d[side][v]==99){d[side][v]=d[side][u]+1;Q[t++]=v;}}}}
  int best=999;for(int x=1;x<8;x+=2)best=min(best,d[0][x]+1+d[1][x]);if(best>9)n9+=wt;if(best>15)n15+=wt;
 }
 assert(n9==exp9[j0*28+j1]&&n15==exp15[j0*28+j1]);cout<<"PASS conditional "<<j0<<" "<<j1<<" failure counts "<<n9<<" "<<n15<<"\n";}
}
