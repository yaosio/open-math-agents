#include <cstdint>
#include <algorithm>
// A key-witness certificate that some consistent orientation of EVERY first
// comparison misses at least one required new edge. Return covered-pair count
// and total, or all if the plain key bound already exceeds budget.
extern "C" unsigned key_waste(const uint16_t* P,unsigned n,unsigned k,unsigned budget) {
 unsigned B[16]={}; const unsigned full=(1u<<n)-1;
 for(unsigned x=0;x<n;++x)for(unsigned y=P[x];y;y&=y-1)B[__builtin_ctz(y)]|=1u<<x;
 unsigned px[120],py[120],remaining=0,total;
 for(unsigned x=0;x<n;++x)for(unsigned y=x+1;y<n;++y)
  if(!((P[x]|B[x])>>y&1)) {px[remaining]=x;py[remaining++]=y;}
 total=remaining;
 unsigned L=(1u<<(k-1))-1;
 do {
  bool good=true;unsigned maxL=0;
  for(unsigned s=L;s;s&=s-1){unsigned x=__builtin_ctz(s);if(B[x]&~L){good=false;break;}if(!(P[x]&L))maxL|=1u<<x;}
  if(good){unsigned U=full^L,mins=0;
   for(unsigned s=U;s;s&=s-1){unsigned x=__builtin_ctz(s);if(!(B[x]&U))mins|=1u<<x;}
   for(unsigned s=mins;s;s&=s-1){
    unsigned e=__builtin_ctz(s),X=maxL&~B[e],Y=mins^(1u<<e);
    unsigned c=__builtin_popcount(X)+__builtin_popcount(Y);
    if(c>budget) return (total<<16)|total;
    if(c!=budget)continue;
    for(unsigned j=0;j<remaining;){
     unsigned x=px[j],y=py[j];
     auto cat=[&](unsigned i){return (L>>i&1)?0u:(i==e?1u:2u);};
     auto waste=[&](unsigned i,unsigned j){return !((X>>i&1)&&cat(j)<=1)&&!((Y>>j&1)&&cat(i)>=1);};
     if((cat(x)<=cat(y)&&waste(x,y))||(cat(y)<=cat(x)&&waste(y,x))){
      --remaining;px[j]=px[remaining];py[j]=py[remaining];
     }else ++j;
    }
    if(!remaining)return (total<<16)|total;
   }
  }
  if(!L)break;unsigned u=L&-L,v=L+u;L=v+(((v^L)/u)>>2);
 }while(L<=full);
 return (total<<16)|(total-remaining);
}
