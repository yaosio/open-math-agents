#include <iostream>
#include <vector>
#include <numeric>
#include <algorithm>
#include <map>
#include <set>
#include <chrono>
#include <cstdlib>
using namespace std;
// generalized small denominator constant-q segment. Integer data a,w with
// y=a/q and C=((i+R-1)*a-w)/q; gcd(a,q)=1.
int Q,A,W,M,P,V; vector<int> as,apos;
int idx(int a,int w,int i){return (apos[a]*(W+1)+w)*P+i;}
void unpack(int s,int&a,int&w,int&i){i=s%P;s/=P;w=s%(W+1);a=as[s/(W+1)];}
int nx(int R,int s){
 int a,w,i;unpack(s,a,w,i);int b=(R-1)*a-w;
 if((a*i+b)%Q)return -1;
 // M multiple of every allowed g dividing a, coprime Q.
 int g=gcd(gcd(abs(b),i),M);
 if(g==1){if(a+Q>A||w+a>W)return -1;return idx(a+Q,w+a,(i+1)%P);}
 if(a%g||(w+a)%g)return -1;
 return idx(a/g,(w+a)/g,(i+1)%P);
}
int main(int argc,char**argv){
 Q=argc>1?atoi(argv[1]):2;A=6*Q;W=48*Q;
 M=1;apos.assign(A+1,-1);for(int a=1;a<=A;a++)if(gcd(a,Q)==1){apos[a]=as.size();as.push_back(a);M=lcm(M,a);}
 P=Q*M;V=as.size()*(W+1)*P;
 if(Q>2){cerr<<"bounded small-q study only\n";return 1;}
 auto t=chrono::steady_clock::now();long long totalstates=0,totalcycles=0,surv=0;int maxBound=0,maxR=0;int rlo=argc>2?atoi(argv[2]):4,rhi=argc>3?atoi(argv[3]):125;
 for(int R=rlo;R<=rhi;R++){
  vector<int>nxt(V),dist(V,0);vector<unsigned char> color(V,0);vector<vector<int>>cycles;vector<int>run;
  for(int s=0;s<V;s++)nxt[s]=nx(R,s);
  int transient=0;
  for(int p=0;p<V;p++)if(!color[p]){
   run.clear();int x=p;while(x>=0&&!color[x]){color[x]=1;run.push_back(x);x=nxt[x];}
   int d=x<0?0:dist[x];if(x>=0&&color[x]==1){auto it=find(run.begin(),run.end(),x);cycles.emplace_back(it,run.end());d=0;}
   for(auto it=run.rbegin();it!=run.rend();it++){color[*it]=2;dist[*it]=++d;transient=max(transient,d);}
  }
  int worstkill=0;
  for(auto&cy:cycles){
   int L=cy.size(),a0,w0,i0;unpack(cy[0],a0,w0,i0);
   // For each p, constraints on actual cycle starting i modulo m:
   // the set of starting residues that inevitably hit an omitted divisor.
   map<int,vector<pair<int,int>>> c;
   bool all=false;int killer=0;
   for(int j=0;j<L;j++){
    int a,w,i;unpack(cy[j],a,w,i);int signedb=(R-1)*a-w,b=abs(signedb),g=gcd(gcd(b,i),M);
    if(!b){all=true;killer=max(killer,1);continue;}
    // p not dividing Q: same argument as q=1.
    for(int p=2;p<=b;p++)if(b%p==0){
     int pp=1;while(b%p==0){b/=p;pp*=p;}
     if(Q%p==0)continue;
     int gp=1,tmp=g;while(tmp%p==0){tmp/=p;gp*=p;}
     if(pp>gp){int mod=gcd(gp*p,L);c[p].push_back({mod,(((-j)%mod)+mod)%mod});killer=max(killer,gp*p/mod);}
    }
    // For Q=2, p=2 forbidden. A hit means i even and a*i+b=0 mod4.
    // Every residue x mod4 at which this holds gives a forbidden
    // starting residue mod gcd(4,L), possibly after at most 4/gcd cycle turns.
    if(Q==2){
     int mod=gcd(4,L);
     for(int x=0;x<4;x+=2)if((a*x+signedb)%4==0){c[2].push_back({mod,(((x-j)%mod)+mod)%mod});killer=max(killer,4/mod);}
    }
   }
   for(auto &[p,v]:c){
    int mod=1;for(auto [m,x]:v)mod=max(mod,m);int delta=gcd(mod,P);bool some=false;
    for(int x=i0%delta;x<mod;x+=delta){bool good=true;for(auto [m,r]:v)if(x%m==r){good=false;break;}if(good){some=true;break;}}
    if(!some)all=true;
   }
   if(!all){surv++;cout<<"SURVIVES Q "<<Q<<" R "<<R<<" length "<<L<<" state "<<a0<<" "<<w0<<" "<<i0<<"\n";}
   else worstkill=max(worstkill,(killer+1)*L);
  }
  totalstates+=V;totalcycles+=cycles.size();int bound=transient+worstkill;if(bound>maxBound){maxBound=bound;maxR=R;}
  cout<<"Q "<<Q<<" R "<<R<<" cycles "<<cycles.size()<<" transient "<<transient<<" cyclekill "<<worstkill<<"\n";
  if(R%10==0)cout.flush();
 }
 cout<<"TOTAL Q "<<Q<<" states "<<totalstates<<" cycles "<<totalcycles<<" surviving "<<surv<<" maxBound "<<maxBound<<" maxR "<<maxR<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
