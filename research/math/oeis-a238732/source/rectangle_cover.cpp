// Cover residual triangular (n,m) domains inside each prime gap by diagonal
// strips induced by a single prime/square witness. Maintain covered prefixes.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):10000000;int small=argc>2?atoi(argv[2]):3;
 vector<bool>s(N+1,true);s[0]=s[1]=false;
 for(int i=2;1LL*i*i<=N;i++)if(s[i])for(int j=i*i;j<=N;j+=i)s[j]=false;
 vector<int>P(N+1),prime;for(int i=2;i<=N;i++){P[i]=s[i]?i:P[i-1];if(s[i])prime.push_back(i);}
 long long cases=0,checks=0,probes=0,multicovers=0,widthupdates=0;auto start=chrono::steady_clock::now();
 vector<int>next;
 for(size_t x=0;x<prime.size();x++){
  int p0=prime[x],q=x+1<prime.size()?prime[x+1]:N;
  int d=q-p0,M=d/2;if(M<4)continue;next.resize(M+1);for(int m=4;m<=M;m++)next[m]=p0+2*m;
  for(int m=4;m<=M;m++)while(next[m]<=q){
   int n=next[m],t=sqrt((n-2)/m);while(1LL*(t+1)*(t+1)<=(n-2)/m)t++;while(1LL*t*t>(n-2)/m)t--;
   int p=0,k=0;checks++;
   auto probe=[&](int z){int hi=n-m*z*z,lo=max(2,hi-m+1);probes++;if(P[hi]>=lo){p=P[hi];k=z;return true;}return false;};
   for(int j=2;j<=min(t,small+1);j++)if(probe(j))break;
   if(!p)for(int j=t;j>=small+2;j--)if(probe(j))break;
   if(!p){cerr<<"FAIL "<<n<<" "<<m<<"\n";return 1;}
   assert(k>=2);
   // For m' to have a strip intersecting n in [p0+2m',q],
   // p+m'k²<=q and p+m'(k²+1)-1>=p0+2m'.
   int kk=k*k;
   int low=max(4,(max(0,p0-p+1)+kk-2)/(kk-1)),high=min(M,(q-p)/kk);
   assert(low<=m&&m<=high);
   int updates=0;
   for(int w=max(m,low);w<=high;w++){
    long long l=1LL*p+1LL*w*kk,h=min((long long)q,1LL*p+1LL*w*(kk+1)-1);
    if(next[w]>=l&&next[w]<=h){
     assert((next[w]-p)/w==kk&&(h-p)/w==kk&&p<next[w]);
     cases+=h-next[w]+1;next[w]=h+1;updates++;
    }
   }
   assert(next[m]>n);widthupdates+=updates;multicovers+=updates>1;
  }
 }
 cout<<"N="<<N<<" small="<<small<<" cases="<<cases<<" checks="<<checks<<" probes="<<probes<<" multi="<<multicovers<<" widthupdates="<<widthupdates<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
