// Exact necessary conditions for the least counterexample at a fixed width.
// A residual pair with gcd(n,m)>1 cannot be the first failure. A first failure
// has an expiring predecessor witness p>m with n-p=m(k²+1), and gap after p>=m+1.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):1000000;vector<bool>s(N+1,true);s[0]=s[1]=false;
 for(int i=2;1LL*i*i<=N;i++)if(s[i])for(int j=i*i;j<=N;j+=i)s[j]=false;
 vector<int>P(N+1),next(N+2,N+1),prime;for(int i=2;i<=N;i++){P[i]=s[i]?i:P[i-1];if(s[i])prime.push_back(i);}
 for(int i=N;i>=2;i--)next[i]=s[i]?i:next[i+1];
 int maxgap=0; long long tot=0,copr=0,nonSquare=0,boundary=0,witnessChecks=0,probes=0;
 auto start=chrono::steady_clock::now();
 for(size_t x=0;x<prime.size();x++){
  int p0=prime[x],z=x+1<prime.size()?prime[x+1]:N;
  int g=z-p0;maxgap=max(maxgap,g);
  for(int m=4;2*m<=g;m++)for(int n=p0+2*m;n<=z;n++){
   tot++;
   if(gcd(n,m)!=1)continue;copr++;
   int q=(n-2)/m,t=sqrt(q);while((t+1)*(t+1)<=q)t++;while(t*t>q)t--;
   if(q==t*t||q==t*t+1)continue;nonSquare++;
   // First failure must have a previous witness at the lower edge, and its next m
   // following integers must all be composite. A p>m ensures p+m<=n.
   bool bd=false;
   for(int k=0;k<=t;k++){
    int p=n-m*(k*k+1);
    if(p<=m)break;
    if(s[p] && next[p+1]>p+m){bd=true;break;}
   }
   if(!bd)continue;boundary++;
   bool ok=false;witnessChecks++;
   for(int k=t;k>=0;k--){
    int hi=min(n-1,n-m*k*k),lo=max(2,n-m*(k*k+1)+1);probes++;
    if(P[hi]>=lo){ok=true;break;}
   }
   if(!ok){cerr<<"FIRST CANDIDATE FAILURE "<<n<<" "<<m<<"\n";return 1;}
  }
 }
 cout<<"N="<<N<<" all="<<tot<<" coprime="<<copr<<" non-square-adjacent="<<nonSquare<<" boundary="<<boundary<<" checked="<<witnessChecks<<" probes="<<probes<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
