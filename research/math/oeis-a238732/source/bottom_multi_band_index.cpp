// All coprime residual lowest-band candidates, compressed by indexing a second
// gap endpoint in residue classes modulo 2*m. No primality tests for candidates
// already solved by the second band. Exact MR only on surviving candidates.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <chrono>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using LL=long long; using U64=uint64_t; using U128=__uint128_t;
LL isqrt(LL n){LL x=sqrt((long double)n);while((x+1)*(x+1)<=n)x++;while(x*x>n)x--;return x;}
U64 mul(U64 a,U64 b,U64 m){return (U128)a*b%m;}
U64 power(U64 a,U64 e,U64 m){U64 v=1;while(e){if(e&1)v=mul(v,a,m);a=mul(a,a,m);e>>=1;}return v;}
bool prime(U64 n){if(n<2)return false;for(unsigned p:{2,3,5,7,11,13,17,19,23,29,31,37})if(n%p==0)return n==p;assert(n<341550071728321ULL);U64 d=n-1;int k=__builtin_ctzll(d);d>>=k;for(unsigned a:{2,3,5,7,11,13,17}){U64 x=power(a,d,n);if(x==1||x==n-1)continue;bool pass=false;for(int j=1;j<k;j++){x=mul(x,x,n);if(x==n-1){pass=true;break;}}if(!pass)return false;}return true;}
LL inband(LL lo,LL hi){lo=max(2LL,lo);if(hi<lo)return 0;for(LL p=hi|1;p>=lo;p-=2)if(p<=hi&&prime(p))return p;return lo<=2&&hi>=2?2:0;}
int main(int argc,char**argv){
 LL N=argc>1?atoll(argv[1]):2400000000000LL;int minm=argc>2?atoi(argv[2]):140,maxm=argc>3?atoi(argv[3]):179;
 int J=argc>4?atoi(argv[4]):8;assert(J>=2 && J<=20); int B=2*(J+1)*isqrt(N*maxm)+(J+1)*maxm+10; auto start=chrono::steady_clock::now();
 vector<bool>s(B+1,true);s[0]=s[1]=false;for(int i=2;1LL*i*i<=B;i++)if(s[i])for(int j=i*i;j<=B;j+=i)s[j]=false;
 // Only store gaps large enough for some width. Complete terminal gap included.
 vector<pair<int,int>> gaps; int p=2;for(int q=3;q<=B;q++)if(s[q]){if(q-p>minm)gaps.emplace_back(p,q);p=q;}if(B+1-p>minm)gaps.emplace_back(p,B+1);
 auto prep=chrono::steady_clock::now(); LL total=0,secondBad=0,top=0,other=0,third=0,checks=0;
 for(int m=minm;m<=maxm;m++){
  LL all=0,bad=0,topm=0,otherm=0,thirdm=0;int B1=2*isqrt(N*m)+m+4,B2=4*isqrt(N*m)+2*m+4;
  vector<vector<int>> index(2*m);int BJ=2*(J+1)*isqrt(N*m)+(J+1)*m+4; vector<bool> badEndpoint(BJ+1,false);vector<bool> cop(m);for(int j=0;j<m;j++)cop[j]=gcd(j,m)==1;
  for(auto [a,b]:gaps){if(a+m>BJ)break;for(int v=a+m;v<=min(b-1,BJ);v++){badEndpoint[v]=true;if(v<=B2&&cop[v%m])index[v%(2*m)].push_back(v);}}
  auto verify=[&](LL u,LL t){
   LL n=m*t*t+u;checks++;assert(n<=N&&gcd(n,(LL)m)==1);LL pp=0;
   // For t>=3, the third-lowest band can also be queried directly by its gap list.
   for(LL j=2;j<=min<LL>(J,t-1);j++){LL w=u+m*j*(2*t-j);assert(w<=BJ);if(!badEndpoint[w]){thirdm++;return;}}
   pp=inband(n-2*m+1,n-1); if(pp){topm++;return;}
   for(LL k=t-J-1;k>=2;k--){LL hi=n-m*k*k;if(inband(hi-m+1,hi)){otherm++;return;}}
   cerr<<"FAIL "<<m<<" "<<n<<" U="<<u<<" t="<<t<<"\n";exit(1);
  };
  for(auto [a,b]:gaps){if(a+m>B1)break;int lo=max(a+m,2*m+2),hi=min(b-1,B1);for(int u=lo;u<=hi;u++)if(cop[u%m]){
    LL t0=((u-2)/m+1)/2,t1=isqrt((N-u)/m); if(t1<t0)continue;all+=t1-t0+1;
    if(t0==1){verify(u,1);bad++;t0++;} if(t1<t0)continue;
    LL v0=u+m*(2*t0-1),v1=u+m*(2*t1-1);assert(v1<=B2);auto &xs=index[v0%(2*m)];
    auto it=lower_bound(xs.begin(),xs.end(),v0),end=upper_bound(it,xs.end(),v1);bad+=end-it;
    for(;it!=end;++it){LL t=((*it-u)/m+1)/2;verify(u,t);}
  }}
  total+=all;secondBad+=bad;top+=topm;other+=otherm;third+=thirdm;
  if(m==minm||m%5==0||m==maxm)cout<<"m="<<m<<" bottom="<<all<<" secondBad="<<bad<<" furtherLowSolved="<<thirdm<<" top="<<topm<<" other="<<otherm<<"\n"<<flush;
 }
 cout<<"N="<<N<<" B="<<B<<" bottom="<<total<<" secondBad="<<secondBad<<" secondSolved="<<total-secondBad<<" furtherLowSolved="<<third<<" top="<<top<<" other="<<other<<" checks="<<checks<<" sieveSeconds="<<chrono::duration<double>(prep-start).count()<<" scanSeconds="<<chrono::duration<double>(chrono::steady_clock::now()-prep).count()<<"\n";
}
