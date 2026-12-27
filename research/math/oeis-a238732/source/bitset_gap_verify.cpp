// Exact interval verifier using odd-prime bitset and direct range masks.
// No full previous-prime array or prime list: 1 bit per odd integer.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Sieve {
 int N;vector<uint64_t>b;
 Sieve(int n):N(n),b((n/2+64)/64,~0ull){
  b[0]&=~1ull; // 1 not prime
  for(int p=3;1LL*p*p<=n;p+=2)if(has(p))
   for(long long x=1LL*p*p;x<=n;x+=2*p){long long i=x/2;b[i>>6]&=~(1ull<<(i&63));}
  int last=(n-1)/2;int k=(last&63)+1;
  if(k<64)b[last>>6]&=(1ull<<k)-1;
  for(size_t w=(last>>6)+1;w<b.size();w++)b[w]=0;
 }
 bool has(int p)const{return p==2 || (p>=3&&p%2&&p<=N&&(b[(p/2)>>6]>>((p/2)&63)&1));}
 int last(int lo,int hi)const{
  if(hi<lo||hi<2)return 0;
  lo=max(lo,3);int a=lo/2,z=(hi-1)/2;
  if(z>=a){
   int wa=a>>6,wz=z>>6;
   int k=(z&63)+1;
   uint64_t x=b[wz]&(k==64?~0ull:(1ull<<k)-1);
   for(int w=wz;;w--){
    if(w==wa)x&=~0ull<<(a&63);
    if(x)return 2*(64*w+63-__builtin_clzll(x))+1;
    if(w==wa)break;x=b[w-1];
   }
  }
  return 0; // prime 2 handled by caller if original lower endpoint was <=2
 }
};
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):10000000;int asc=argc>2?atoi(argv[2]):0;
 auto t0=chrono::steady_clock::now();Sieve s(N);auto start=chrono::steady_clock::now();
 long long cases=0,checks=0,probes=0,gaps=0,widths=0;int maxgap=0;
 auto process=[&](int p0,int q){
  int d=q-p0;maxgap=max(maxgap,d);if(d<8)return;gaps++;
  for(int m=4;2*m<=d;m++){
   widths++;
   for(int n=p0+2*m;n<=q;){
    int Q=(n-2)/m,t=sqrt(Q);while(1LL*(t+1)*(t+1)<=Q)t++;while(1LL*t*t>Q)t--;
    int p=0,k=0;checks++;
    for(int j=1;j<=t;j++){
     int z=asc?j:t+1-j;int hi=n-m*z*z,lo=max(2,hi-m+1);probes++;
     p=s.last(lo,hi);if(!p&&lo<=2&&hi>=2)p=2;
     if(p){k=z;break;}
    }
    if(!p){cerr<<"FAIL "<<n<<" "<<m<<"\n";exit(1);}
    int end=min(q,p+m*(k*k+1)-1);
    assert(p<n&&s.has(p)&&(n-p)/m==k*k&&(end-p)/m==k*k&&end>=n);
    cases+=end-n+1;n=end+1;
   }
  }
 };
 int p0=2;
 for(size_t w=0;w<s.b.size();w++){
  uint64_t x=s.b[w];while(x){int k=__builtin_ctzll(x);int q=2*(64*w+k)+1;assert(q<=N);process(p0,q);p0=q;x&=x-1;}
 }
 if(p0<N)process(p0,N);
 cout<<"N="<<N<<" asc="<<asc<<" gapmax="<<maxgap<<" gaps="<<gaps<<" gap_width_pairs="<<widths<<" cases="<<cases<<" checks="<<checks<<" probes="<<probes<<" sieve_bytes="<<s.b.size()*8<<" setup="<<chrono::duration<double>(start-t0).count()<<" scan="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
