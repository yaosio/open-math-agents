#define main collect_main
#include "prefix_collect.cpp"
#undef main
#include <immintrin.h>
int eccentricity(Mask const&m){U fr=1,seen=1;int t=0;while((fr=step(fr,m)&~seen)){seen|=fr;t++;}return t;}

using V=__m512i;
template<int S> inline void rstep(V &l,V &h,V fl,V fh,V ml,V mh){
 V a=fl&ml,b=fh&mh;
 if constexpr(S==64)l=l|b;else{l=l|_mm512_srli_epi64(a,S)|_mm512_slli_epi64(b,64-S);h=h|_mm512_srli_epi64(b,S);}
}
template<int S> inline void lstep(V &l,V &h,V fl,V fh,V ml,V mh){
 V a=fl&ml,b=fh&mh;
 if constexpr(S==64)h=h|a;else{h=h|_mm512_slli_epi64(b,S)|_mm512_srli_epi64(a,64-S);l=l|_mm512_slli_epi64(a,S);}
}
int batch_ecc(const array<Mask,8>&g){
 V ml[14],mh[14];
 for(int e=0;e<14;e++){
  ml[e]=_mm512_set_epi64((uint64_t)g[7][e],(uint64_t)g[6][e],(uint64_t)g[5][e],(uint64_t)g[4][e],(uint64_t)g[3][e],(uint64_t)g[2][e],(uint64_t)g[1][e],(uint64_t)g[0][e]);
  mh[e]=_mm512_set_epi64((uint64_t)(g[7][e]>>64),(uint64_t)(g[6][e]>>64),(uint64_t)(g[5][e]>>64),(uint64_t)(g[4][e]>>64),(uint64_t)(g[3][e]>>64),(uint64_t)(g[2][e]>>64),(uint64_t)(g[1][e]>>64),(uint64_t)(g[0][e]>>64));
 }
 V sl=_mm512_set1_epi64(1),sh=_mm512_setzero_si512(),fl=sl,fh=sh;int t=0;
 while(true){V l=_mm512_setzero_si512(),h=l;
#define S(I,Z) rstep<Z>(l,h,fl,fh,ml[2*I],mh[2*I]);lstep<Z>(l,h,fl,fh,ml[2*I+1],mh[2*I+1]);
 S(0,1) S(1,2) S(2,4) S(3,8) S(4,16) S(5,32) S(6,64)
#undef S
  fl=_mm512_andnot_si512(sl,l);fh=_mm512_andnot_si512(sh,h);
  if(!(_mm512_test_epi64_mask(fl,fl)|_mm512_test_epi64_mask(fh,fh)))return t;
  sl=sl|fl;sh=sh|fh;t++;
 }
}

int batch_start(const Mask&g,int first){V ml[14],mh[14];for(int e=0;e<14;e++){ml[e]=_mm512_set1_epi64((uint64_t)g[e]);mh[e]=_mm512_set1_epi64((uint64_t)(g[e]>>64));}
 alignas(64) uint64_t l[8]{},h[8]{};for(int j=0;j<8;j++){int i=first+j;if(i<64)l[j]=1ULL<<i;else h[j]=1ULL<<(i-64);}
 V sl=_mm512_load_si512(l),sh=_mm512_load_si512(h),fl=sl,fh=sh;int t=0;
 while(true){V l=_mm512_setzero_si512(),h=l;
#define S(I,Z) rstep<Z>(l,h,fl,fh,ml[2*I],mh[2*I]);lstep<Z>(l,h,fl,fh,ml[2*I+1],mh[2*I+1]);
 S(0,1) S(1,2) S(2,4) S(3,8) S(4,16) S(5,32) S(6,64)
#undef S
  fl=_mm512_andnot_si512(sl,l);fh=_mm512_andnot_si512(sh,h);
  if(!(_mm512_test_epi64_mask(fl,fl)|_mm512_test_epi64_mask(fh,fh)))return t;
  sl=sl|fl;sh=sh|fh;t++;
 }
}


int main(){mt19937 rng(982333);n=7;N=128;full=~U(0);for(int p=0;p<14;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];int D[128];for(int k=0;k<10000;k++){Node s;int pct=1+rng()%70;for(int p=0;p<14;p++)for(int e=0;e<14;e++)if(p!=e&&rng()%100<pct)s.a[e]|=1u<<p;auto g=masks(s);int a=(rng()%16)*8,b=0;for(int j=0;j<8;j++)b=max(b,distances(g,a+j,D));assert(batch_start(g,a)==b);}cout<<"10000 same-graph eight-start vector controls passed"<<endl;}
