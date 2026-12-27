#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):1000000;bool jump=argc<3||atoi(argv[2]);
 vector<bool> sieve(N+1,true);sieve[0]=sieve[1]=false;
 for(int i=2;1LL*i*i<=N;i++)if(sieve[i])for(int j=i*i;j<=N;j+=i)sieve[j]=false;
 vector<int>P(N+1);for(int i=2;i<=N;i++)P[i]=sieve[i]?i:P[i-1];
 long long cases=0,checks=0,probes=0,failed=0,exact_q=0,firstband=0;int maxgap=0;
 auto start=chrono::steady_clock::now();
 for(int n=3;n<=N;n++){
  int d=n-P[n-1];maxgap=max(maxgap,d);
  // All widths m>d/2 already have the last prime at quotient 0 or1.
  for(int m=4;m<=d/2;){
   int w=m;int q=(n-2)/m;int t=sqrt(q);while((t+1)*(t+1)<=q)t++;while(t*t>q)t--;
   int p=0,k=0;checks++;
   for(int jj=1;jj<=t;jj++){int j=jump?jj:t+1-jj;
    int hi=n-m*j*j,lo=max(2,hi-m+1);probes++;
    if(P[hi]>=lo){p=P[hi];k=j;break;}
   }
   if(!p){cout<<"FAIL "<<n<<" "<<m<<"\n";failed++;return 1;}
   if(k==t)firstband++;
   assert((n-p)/m==k*k&&sieve[p]&&p<n);
   if(jump)w=min(d/2,(n-p)/(k*k));
   assert(w>=m&&(n-p)/w==k*k);
   cases+=w-m+1;m=w+1;
  }
 }
 cout<<"N="<<N<<" jump="<<jump<<" maxgap="<<maxgap<<" widths_covered="<<cases<<" width_checks="<<checks<<" band_probes="<<probes<<" lowest_band_successes="<<firstband<<" failures="<<failed<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
