// Count exactly the first-failure candidates after lowest-band and coprime pruning,
// without enumerating n or t. U determines residue class and full t interval.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
long long isqrt(long long n){long long x=sqrt((long double)n);while((x+1)*(x+1)<=n)x++;while(x*x>n)x--;return x;}
int main(int argc,char**argv){
 long long N=argc>1?atoll(argv[1]):2400000000000LL;int minm=argc>2?atoi(argv[2]):100,maxm=argc>3?atoi(argv[3]):281;
 int B=2*isqrt(N*maxm)+maxm+4;
 vector<bool>s(B+1,true);s[0]=s[1]=false;for(int i=2;1LL*i*i<=B;i++)if(s[i])for(int j=i*i;j<=B;j+=i)s[j]=false;
 vector<long long>cnt(maxm+1),us(maxm+1);int p=2;
 auto gap=[&](int q){for(int m=minm;m<=min(maxm,q-p-1);m++){
  int maxu=min<long long>(q-1,2*isqrt(N*m)+m+3);
  for(int U=p+m;U<=maxu;U++){
   if(gcd(U,m)!=1||U>N)continue;
   long long z=(U-2)/m;if(z<2)continue;
   long long a=(z+1)/2,b=isqrt((N-U)/m);
   if(a<=b){cnt[m]+=b-a+1;us[m]++;}
  }
 }};
 for(int q=3;q<=B;q++)if(s[q]){gap(q);p=q;}
 gap(B+1);
 long long tot=0;
 for(int m=minm;m<=maxm;m++){tot+=cnt[m];if(m%5==0||m==minm||m==maxm)cout<<"m="<<m<<" low_U="<<us[m]<<" n_candidates="<<cnt[m]<<"\n";}
 cout<<"N="<<N<<" B="<<B<<" total="<<tot<<"\n";
}
