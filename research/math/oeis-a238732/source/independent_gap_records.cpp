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
 int N=argc>1?atoi(argv[1]):1000000000;auto t=chrono::steady_clock::now();Sieve s(N);
 int p=2,record=0;long long count=1;
 for(size_t w=0;w<s.b.size();w++){uint64_t x=s.b[w];while(x){int k=__builtin_ctzll(x);int q=2*(64*w+k)+1;if(q-p>record){record=q-p;cout<<p<<" "<<q<<" "<<record<<"\n";}p=q;count++;x&=x-1;}}
 if(N-p+1>record)record=N-p+1;
 cout<<"N="<<N<<" primes="<<count<<" last="<<p<<" max_interval_gap="<<record<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
