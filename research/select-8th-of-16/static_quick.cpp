#include <cstdint>
#include <algorithm>
extern "C" unsigned quick_static(const uint16_t* P,unsigned n,unsigned k){
 unsigned B[16]={}; const unsigned full=(1u<<n)-1;
 for(unsigned x=0;x<n;++x)for(unsigned y=P[x];y;y&=y-1)B[__builtin_ctz(y)]|=1u<<x;
 uint64_t C=0,fg=0,fgd=0;unsigned key=0;
 const unsigned t=k-1;unsigned L=(1u<<t)-1;
 do {
  bool good=true;unsigned maxL=0;
  for(unsigned s=L;s;s&=s-1){unsigned x=__builtin_ctz(s);if(B[x]&~L){good=false;break;}if(!(P[x]&L))maxL|=1u<<x;}
  if(good){unsigned U=full^L,mins=0;
   for(unsigned s=U;s;s&=s-1){unsigned x=__builtin_ctz(s);if(!(B[x]&U))mins|=1u<<x;}
   unsigned z=__builtin_popcount(mins);if(z){unsigned b=z-1;C+=z;fg+=1ull<<b;
    for(unsigned s=mins;s;s&=s-1){unsigned e=__builtin_ctz(s),rest=maxL&~B[e],a=__builtin_popcount(rest);key=std::max(key,a+b);if((rest>>e)==0)fgd+=1ull<<a;}
   }
  }
  if(!L)break;unsigned u=L&-L,v=L+u;L=v+(((v^L)/u)>>2);
 }while(L<=full);
 uint64_t phi=fg+fgd-C;unsigned lb=phi>1?64-__builtin_clzll(phi-1):0;return std::max(lb,key);
}
