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
struct Row { vector<U64> words; vector<int> nonzero; };
LL floordiv(LL a,LL b){LL q=a/b;return q-(a<0 && a%b!=0);}
U64 readshift(const vector<U64>& words,LL x){LL q=floordiv(x,64); int b=x-64*q;auto get=[&](LL i){return i>=0&&i<(LL)words.size()?words[i]:0ULL;};U64 lo=get(q);return b?(lo>>b)|(get(q+1)<<(64-b)):lo;}
U64 lowbits(int n){return n>=64?~0ULL:n<=0?0ULL:(1ULL<<n)-1;}
LL isqrt(LL n){LL x=sqrt((long double)n);while((x+1)*(x+1)<=n)x++;while(x*x>n)x--;return x;}
U64 mul(U64 a,U64 b,U64 m){return (U128)a*b%m;}
U64 power(U64 a,U64 e,U64 m){U64 v=1;while(e){if(e&1)v=mul(v,a,m);a=mul(a,a,m);e>>=1;}return v;}
bool prime(U64 n){if(n<2)return false;for(unsigned p:{2,3,5,7,11,13,17,19,23,29,31,37})if(n%p==0)return n==p;assert(n<341550071728321ULL);U64 d=n-1;int k=__builtin_ctzll(d);d>>=k;for(unsigned a:{2,3,5,7,11,13,17}){U64 x=power(a,d,n);if(x==1||x==n-1)continue;bool pass=false;for(int j=1;j<k;j++){x=mul(x,x,n);if(x==n-1){pass=true;break;}}if(!pass)return false;}return true;}
LL inband(LL lo,LL hi){lo=max(2LL,lo);if(hi<lo)return 0;for(LL p=hi|1;p>=lo;p-=2)if(p<=hi&&prime(p))return p;return lo<=2&&hi>=2?2:0;}
int main(int argc,char**argv){
 LL N=argc>1?atoll(argv[1]):2400000000000LL;int minm=argc>2?atoi(argv[2]):140,maxm=argc>3?atoi(argv[3]):179;
 int J=argc>4?atoi(argv[4]):8;assert(J>=3 && J<=20); int B=2*(J+1)*isqrt(N*maxm)+(J+1)*maxm+10; auto start=chrono::steady_clock::now();
 vector<bool>s(B+1,true);s[0]=s[1]=false;for(int i=2;1LL*i*i<=B;i++)if(s[i])for(int j=i*i;j<=B;j+=i)s[j]=false;
 // Only store gaps large enough for some width. Complete terminal gap included.
 vector<pair<int,int>> gaps; int p=2;for(int q=3;q<=B;q++)if(s[q]){if(q-p>minm)gaps.emplace_back(p,q);p=q;}if(B+1-p>minm)gaps.emplace_back(p,B+1);
 auto prep=chrono::steady_clock::now(); LL total=0,secondBad=0,top=0,other=0,third=0,checks=0;
 for(int m=minm;m<=maxm;m++){
  LL all=0,bad=0,topm=0,otherm=0,thirdm=0;int B1=2*isqrt(N*m)+m+4,B2=4*isqrt(N*m)+2*m+4;
  int K=argc>5?atoi(argv[5]):4; assert(K>=2&&K<=J); vector<vector<Row>> I(K+1);vector<int> bounds(K+1);int BJ=2*(J+1)*isqrt(N*m)+(J+1)*m+4; vector<bool> badEndpoint(BJ+1,false);vector<bool> cop(m);for(int j=0;j<m;j++)cop[j]=gcd(j,m)==1;
  for(int j=1;j<=K;j++){bounds[j]=2*(j+1)*isqrt(N*m)+(j+1)*m+4;I[j].resize(2*j*m);for(auto &r:I[j])r.words.assign(bounds[j]/(2*j*m)/64+2,0);}
  for(auto [a,b]:gaps){if(a+m>BJ)break;for(int v=a+m;v<=min(b-1,BJ);v++){badEndpoint[v]=true;if(!cop[v%m])continue;for(int j=1;j<=K;j++)if(v<=bounds[j]){int q=v/(2*j*m);I[j][v%(2*j*m)].words[q/64]|=1ULL<<(q%64);}}}
  for(auto &r:I[1])for(int q=0;q<(int)r.words.size();q++)if(r.words[q])r.nonzero.push_back(q);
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
    // Early t values do not have all K nonzero bands.
    for(;t0<=min<LL>(t1,K);t0++){LL v=u+m*(2*t0-1);if(t0==1||badEndpoint[v]){verify(u,t0);bad++;}}if(t0>t1)continue;
    LL off[21],res[21];for(int j=1;j<=K;j++){LL v=u-1LL*m*j*j;off[j]=floordiv(v,2*j*m);res[j]=v-2*j*m*off[j];}
    LL x0=t0+off[1],x1=t1+off[1];assert(x0>=0);auto &row=I[1][res[1]];
    auto it=lower_bound(row.nonzero.begin(),row.nonzero.end(),x0/64),end=upper_bound(it,row.nonzero.end(),x1/64);
    for(;it!=end;it++){LL x=64LL*(*it);U64 mask=row.words[*it]&lowbits(x1-x+1)&~lowbits(x0-x);bad+=__builtin_popcountll(mask);U64 survive=mask;
      for(int j=2;j<=K && survive;j++)survive&=readshift(I[j][res[j]].words,x+off[j]-off[1]);thirdm+=__builtin_popcountll(mask^survive);
      while(survive){int b=__builtin_ctzll(survive);survive&=survive-1;verify(u,x+b-off[1]);}
    }
  }}
  total+=all;secondBad+=bad;top+=topm;other+=otherm;third+=thirdm;
  if(m==minm||m%5==0||m==maxm)cout<<"m="<<m<<" bottom="<<all<<" secondBad="<<bad<<" furtherLowSolved="<<thirdm<<" top="<<topm<<" other="<<otherm<<"\n"<<flush;
 }
 cout<<"N="<<N<<" B="<<B<<" bottom="<<total<<" secondBad="<<secondBad<<" secondSolved="<<total-secondBad<<" furtherLowSolved="<<third<<" top="<<top<<" other="<<other<<" checks="<<checks<<" sieveSeconds="<<chrono::duration<double>(prep-start).count()<<" scanSeconds="<<chrono::duration<double>(chrono::steady_clock::now()-prep).count()<<"\n";
}
