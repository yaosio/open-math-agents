#include <immintrin.h>
using V512=__m512i;
template<int S> inline void c_right(V512 &l,V512 &h,V512 a,V512 b){if constexpr(S==64)l=l|b;else{l=l|_mm512_srli_epi64(a,S)|_mm512_slli_epi64(b,64-S);h=h|_mm512_srli_epi64(b,S);}}
template<int S> inline void c_left(V512 &l,V512 &h,V512 a,V512 b){if constexpr(S==64)h=h|a;else{h=h|_mm512_slli_epi64(b,S)|_mm512_srli_epi64(a,64-S);l=l|_mm512_slli_epi64(a,S);}}
template<int S> inline void c_step(V512 &l,V512 &h,V512 fl,V512 fh,V512 ml,V512 mh,V512 ul,V512 uh,bool rev){
 if(!rev){c_right<S>(l,h,fl&ml,fh&mh);c_left<S>(l,h,fl&ul,fh&uh);}
 else{V512 a=_mm512_setzero_si512(),b=a;c_left<S>(a,b,fl,fh);l=l|(a&ml);h=h|(b&mh);a=b=_mm512_setzero_si512();c_right<S>(a,b,fl,fh);l=l|(a&ul);h=h|(b&uh);}
}
inline void c_next(V512&l,V512&h,V512 fl,V512 fh,V512*ml,V512*mh,bool rev){
 l=h=_mm512_setzero_si512();
 #define CS(I,Z) c_step<Z>(l,h,fl,fh,ml[2*I],mh[2*I],ml[2*I+1],mh[2*I+1],rev)
 CS(0,1);CS(1,2);CS(2,4);CS(3,8);CS(4,16);CS(5,32);CS(6,64);
 #undef CS
}
struct BatchCenterResult{int lane=-1,start=-1,best=0;};
BatchCenterResult batch_center(array<Mask,8>const&g,array<U,8> pending,int count,int target,long long&centers,long long&skips){
 V512 ml[14],mh[14];alignas(64) uint64_t al[8],ah[8];
 for(int e=0;e<14;e++){for(int j=0;j<8;j++){al[j]=(uint64_t)g[j][e];ah[j]=(uint64_t)(g[j][e]>>64);}ml[e]=_mm512_load_si512(al);mh[e]=_mm512_load_si512(ah);}
 U covered[8][128]{};int best=0;
 for(;;){
  int s[8],d[8]{},cap[8]{};unsigned active=0;
  for(int j=0;j<8;j++){s[j]=-1;al[j]=ah[j]=0;if(j<count&&pending[j]){s[j]=first(pending[j]);U m=bit(s[j]);al[j]=(uint64_t)m;ah[j]=(uint64_t)(m>>64);active|=1<<j;centers++;}}
  if(!active)return {-1,-1,best};
  V512 startl=_mm512_load_si512(al),starth=_mm512_load_si512(ah),sl=startl,sh=starth,fl=sl,fh=sh;
  for(int t=1;;t++){
   V512 l,h;c_next(l,h,fl,fh,ml,mh,false);fl=_mm512_andnot_si512(sl,l);fh=_mm512_andnot_si512(sh,h);
   unsigned nonempty=_mm512_test_epi64_mask(fl,fl)|_mm512_test_epi64_mask(fh,fh);if(!nonempty)break;
   while(nonempty){int j=__builtin_ctz(nonempty);nonempty&=nonempty-1;d[j]=t;if(t>=target)return{j,s[j],t};}
   sl=sl|fl;sh=sh|fh;
  }
  _mm512_store_si512(al,sl);_mm512_store_si512(ah,sh);U seen[8];int maxcap=0;
  for(int j=0;j<8;j++){seen[j]=U(al[j])|(U(ah[j])<<64);if(s[j]>=0){best=max(best,d[j]);cap[j]=target-1-d[j];maxcap=max(maxcap,cap[j]);}}
  sl=fl=startl;sh=fh=starth;
  for(int t=1;t<=maxcap;t++){
   V512 l,h;c_next(l,h,fl,fh,ml,mh,true);fl=_mm512_andnot_si512(sl,l);fh=_mm512_andnot_si512(sh,h);
   unsigned allow=0;for(int j=0;j<count;j++)if(s[j]>=0&&cap[j]>=t)allow|=1<<j;
   fl=_mm512_maskz_mov_epi64((__mmask8)allow,fl);fh=_mm512_maskz_mov_epi64((__mmask8)allow,fh);
   if(!(_mm512_test_epi64_mask(fl,fl)|_mm512_test_epi64_mask(fh,fh)))break;
   sl=sl|fl;sh=sh|fh;
  }
  _mm512_store_si512(al,sl);_mm512_store_si512(ah,sh);
  for(int j=0;j<count;j++)if(s[j]>=0){U back=U(al[j])|(U(ah[j])<<64);U cut=pending[j]&seen[j]&back;
   if(pop(seen[j])>=N-target)cut=pending[j]&back;
   else{U q=pending[j]&back&~cut;while(q){int x=first(q);q&=q-1;covered[j][x]|=seen[j];if(pop(covered[j][x])>=N-target||(covered[j][x]&bit(x)))cut|=bit(x);}}
   skips+=pop(cut)-1;pending[j]&=~cut;
  }
 }
}
