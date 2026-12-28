#include <iostream>
#include <vector>
#include <numeric>
#include <algorithm>
#include <map>
#include <set>
#include <cstdlib>
#include <chrono>
using namespace std;
// State (a,w,i mod 60) where shadow is integer a, w=(i+R-1)*a-C.
// In a constant denominator-1 segment, exact gcd divides a in 1..6,
// hence equals gcd(i,b,60) with b=(R-1)*a-w. Overapproximate truncated gcd.
const int A=6,W=48,M=60,V=A*(W+1)*M;
int idx(int a,int w,int i){return ((a-1)*(W+1)+w)*M+i;}
void unpack(int s,int &a,int&w,int&i){i=s%M;s/=M;w=s%(W+1);a=s/(W+1)+1;}
int nexts(int R,int s){
 int a,w,i;unpack(s,a,w,i);int b=(R-1)*a-w;
 int g=gcd(gcd(abs(b),i),M);
 if(g==1){if(a==A||w+a>W)return -1;return idx(a+1,w+a,(i+1)%M);}
 if(a%g||(w+a)%g)return -1;
 return idx(a/g,(w+a)/g,(i+1)%M);
}
int main(){
 auto t=chrono::steady_clock::now();long long totalstates=0,totalcycles=0,validcycles=0;int maxTransient=0,maxBound=0;int maxR=0;
 for(int R=4;R<=125;R++){
  vector<int>nxt(V),color(V,0),dist(V,0);vector<vector<int>> cycles;vector<int> run;
  for(int s=0;s<V;s++)nxt[s]=nexts(R,s);
  int localMax=0;
  for(int p=0;p<V;p++)if(!color[p]){
   run.clear();int x=p;
   while(x>=0&&!color[x]){color[x]=1;run.push_back(x);x=nxt[x];}
   int d=x<0?0:dist[x];
   if(x>=0&&color[x]==1){auto it=find(run.begin(),run.end(),x);cycles.emplace_back(it,run.end());d=0;}
   for(auto it=run.rbegin();it!=run.rend();it++){color[*it]=2;dist[*it]=++d;localMax=max(localMax,d);}
  }
  // Every actual cycle has period L multiple of M. At a cycle phase,
  // for each prime power p^e | b with e>v_p(g0), a hitting index i divisible
  // by p^(v_p(g0)+1) would make the actual gcd larger than allowed.
  // Such hit occurs along i+j+kL iff i+j divisible by gcd(p^e,L).
  // Check possible stroboscopic residues modulo gcd(p^e,L) for each p.
  int worstkill=0;
  for(auto &cy:cycles){
   int L=cy.size(),a0,w0,i0;unpack(cy[0],a0,w0,i0);map<int,vector<pair<int,int>>> constraints;bool all=false;int killer=0;
   // Include b=0 separately: then on cycle phase actual gcd(C,i)=i;
   // at i>6 this is impossible, even though truncated model may allow it.
   for(int j=0;j<L;j++){
    int a,w,i;unpack(cy[j],a,w,i);int b=abs((R-1)*a-w),g=gcd(gcd(b,i),M);
    if(b==0){all=true;killer=max(killer,1);continue;}
    for(int p=2;p<=b;p++)if(b%p==0){
     int pp=1;while(b%p==0){b/=p;pp*=p;}
     int gp=1,temp=g;while(temp%p==0){temp/=p;gp*=p;}
     if(pp>gp){int P=gp*p,mod=gcd(P,L);constraints[p].push_back({mod,j});killer=max(killer,P/mod);}
    }
   }
   for(auto &[p,c]:constraints){
    int mod=1;for(auto [m,j]:c)mod=max(mod,m);
    bool some=false;int step=gcd(mod,M);
    for(int x=i0%step;x<mod;x+=step){bool good=true;for(auto [m,j]:c)if((x+j)%m==0){good=false;break;}if(good){some=true;break;}}
    if(!some)all=true;
   }
   if(!all){validcycles++;cout<<"SURVIVES R "<<R<<" length "<<L<<" state "<<a0<<" "<<w0<<" "<<i0<<"\n";}
   else worstkill=max(worstkill,(killer+1)*L);
  }
  totalstates+=V;totalcycles+=cycles.size();maxTransient=max(maxTransient,localMax);
  int bound=localMax+worstkill;if(bound>maxBound){maxBound=bound;maxR=R;}
  cout<<"R "<<R<<" cycles "<<cycles.size()<<" transient "<<localMax<<" cycle kill bound "<<worstkill<<"\n";
 }
 cout<<"TOTAL states "<<totalstates<<" cycles "<<totalcycles<<" surviving "<<validcycles<<" maxTransient "<<maxTransient<<" maxBound "<<maxBound<<" maxR "<<maxR<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
