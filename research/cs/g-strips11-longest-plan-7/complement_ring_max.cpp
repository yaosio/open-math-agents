// Exact diameter of pure complement cycle on r variables, row options
// absent, one conditional guard at same bin, or unconditional.
// These also bound frozen core slices of unicyclic incidence graphs.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){for(int n=1;n<=6;n++){int N=1<<n;U full=N==64?~U(0):(1ULL<<N)-1,T[12]{},OLD[12]{};
 for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=1ULL<<u;for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 int neighbor[12];for(int i=0;i<n;i++){int a=2*i+1,b=2*((i+1)%n);neighbor[a]=b;neighbor[b]=a;}
 U M[12]{},opt[12][3]{};for(int e=0;e<2*n;e++){opt[e][1]=T[neighbor[e]]&OLD[e];opt[e][2]=OLD[e];}
 int best=0;long long count=0;auto t=chrono::steady_clock::now();
 auto rec=[&](auto&&self,int e)->void{if(e<2*n){for(int k=0;k<3;k++){M[e]=opt[e][k];self(self,e+1);}return;}count++;
  for(int s=0;s<N;s++){U f=1ULL<<s,seen=f;int d=0;while(f){U q=0;for(int i=0;i<n;i++){int z=1<<i;q|=((f&M[2*i])>>z)|((f&M[2*i+1])<<z);}f=q&~seen&full;if(f){seen|=f;d++;}}best=max(best,d);}
 };
 rec(rec,0);cout<<n<<" ring graphs "<<count<<" exact max "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}}
