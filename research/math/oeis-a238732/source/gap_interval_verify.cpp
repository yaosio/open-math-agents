// Exact finite verification: process n intervals inside prime gaps, one witness covers
// all n up to p+m*(k^2+1)-1. No hidden cutoff on width or square bands.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):1000000;int mode=argc>2?atoi(argv[2]):1;
 vector<bool>s(N+1,true);s[0]=s[1]=false;
 for(int i=2;1LL*i*i<=N;i++)if(s[i])for(int j=i*i;j<=N;j+=i)s[j]=false;
 vector<int>P(N+1),prime;for(int i=2;i<=N;i++){P[i]=s[i]?i:P[i-1];if(s[i])prime.push_back(i);}
 long long cases=0,checks=0,probes=0,gaps=0,widths=0;int maxgap=0;
 auto start=chrono::steady_clock::now();
 for(size_t x=0;x<prime.size();x++){
  int p0=prime[x],q=x+1<prime.size()?prime[x+1]:N;if(q<=p0)continue;
  int d=q-p0;maxgap=max(maxgap,d);
  if(d<8)continue;gaps++;
  for(int m=4;2*m<=d;m++){
   widths++;
   for(int n=p0+2*m;n<=q;){
    int t=sqrt((n-2)/m);while((t+1)*(t+1)<=(n-2)/m)t++;while(t*t>(n-2)/m)t--;
    int p=0,k=0;checks++;
    for(int j=1;j<=t;j++){int z=mode==2?j:t+1-j;int hi=n-m*z*z,lo=max(2,hi-m+1);probes++;
     if(P[hi]>=lo){p=P[hi];k=z;break;}
    }
    if(!p){cerr<<"FAIL "<<n<<" "<<m<<"\n";return 1;}
    int end=mode?min(q,p+m*(k*k+1)-1):n;
    assert(p<n&&s[p]&&(n-p)/m==k*k&&(end-p)/m==k*k&&end>=n);
    cases+=end-n+1;n=end+1;
   }
  }
 }
 cout<<"N="<<N<<" mode="<<mode<<" gapmax="<<maxgap<<" gaps="<<gaps<<" gap_width_pairs="<<widths<<" cases="<<cases<<" checks="<<checks<<" probes="<<probes<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
