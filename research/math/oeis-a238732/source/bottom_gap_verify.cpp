// Count exactly the first-failure candidates after lowest-band and coprime pruning,
// without enumerating n or t. U determines residue class and full t interval.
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
long long isqrt(long long n){long long x=sqrt((long double)n);while((x+1)*(x+1)<=n)x++;while(x*x>n)x--;return x;}

using U64=uint64_t;using U128=__uint128_t;
U64 mul(U64 a,U64 b,U64 m){return (U128)a*b%m;}
U64 power(U64 a,U64 e,U64 m){U64 v=1;while(e){if(e&1)v=mul(v,a,m);a=mul(a,a,m);e>>=1;}return v;}
bool prime(U64 n){
 if(n<2)return false;
 for(unsigned p:{2,3,5,7,11,13,17,19,23,29,31,37})if(n%p==0)return n==p;
 assert(n<341550071728321ULL);
 U64 d=n-1;int k=__builtin_ctzll(d);d>>=k;
 for(unsigned a:{2,3,5,7,11,13,17}){
  U64 x=power(a,d,n);if(x==1||x==n-1)continue;bool pass=false;
  for(int j=1;j<k;j++){x=mul(x,x,n);if(x==n-1){pass=true;break;}}if(!pass)return false;
 }
 return true;
}
long long inband(long long lo,long long hi){
 lo=max(2LL,lo);if(hi<lo)return 0;
 for(long long p=hi|1;p>=lo;p-=2)if(p<=hi&&prime(p))return p;
 return lo<=2&&hi>=2?2:0;
}
int main(int argc,char**argv){
 long long N=argc>1?atoll(argv[1]):2400000000000LL;int minm=argc>2?atoi(argv[2]):100,maxm=argc>3?atoi(argv[3]):281;
 int B=2*isqrt(N*maxm)+maxm+4;
 vector<bool>s(B+1,true);s[0]=s[1]=false;for(int i=2;1LL*i*i<=B;i++)if(s[i])for(int j=i*i;j<=B;j+=i)s[j]=false;
 vector<long long>cnt(maxm+1),us(maxm+1);int p=2;long long top=0,other=0;auto start=chrono::steady_clock::now();
 auto gap=[&](int q){for(int m=minm;m<=min(maxm,q-p-1);m++){
  int maxu=min<long long>(q-1,2*isqrt(N*m)+m+3);
  for(int U=p+m;U<=maxu;U++){
   if(gcd(U,m)!=1||U>N)continue;
   long long z=(U-2)/m;if(z<2)continue;
   long long a=(z+1)/2,b=isqrt((N-U)/m);
   if(a<=b){
    cnt[m]+=b-a+1;us[m]++;
    for(long long t=a;t<=b;t++){
     long long n=1LL*m*t*t+U;
     long long pp=inband(n-2*m+1,n-1);
     if(pp){assert((n-pp)/m<=1);top++;continue;}
     for(long long k=t-1;k>=2;k--){
      long long hi=n-m*k*k,lo=hi-m+1;
      pp=inband(lo,hi);if(pp){assert((n-pp)/m==k*k);break;}
     }
     if(!pp){cerr<<"FAIL candidate "<<m<<" "<<n<<" U="<<U<<" t="<<t<<"\n";exit(1);}
     other++;
    }
   }
  }
 }};
 for(int q=3;q<=B;q++)if(s[q]){gap(q);p=q;}
 gap(B+1);
 long long tot=0;
 for(int m=minm;m<=maxm;m++){tot+=cnt[m];if(m%5==0||m==minm||m==maxm)cout<<"m="<<m<<" low_U="<<us[m]<<" n_candidates="<<cnt[m]<<"\n";}
 cout<<"N="<<N<<" B="<<B<<" total="<<tot<<" top="<<top<<" other="<<other<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
