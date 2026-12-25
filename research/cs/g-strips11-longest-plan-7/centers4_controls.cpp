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

// Directed SCC-center bound: x,s mutually reachable imply same reachable
// goal set; ecc(x)<=d(x,s)+ecc(s). Two-ended BFS covers many starts.
long long actualCenters=0,centerExcluded=0;
// One forward and one reverse BFS at each chosen state jointly cover
// rows (sources) AND columns (targets) of the ordered distance matrix.
int centersearch(Mask const&g,int threshold,int&source){U rows=full,cols=full,coveredR[128]{},coveredC[128]{};int best=0;
 while(rows&&cols){U cand=rows&cols;if(!cand)cand=pop(rows)<pop(cols)?rows:cols;int s=first(cand);actualCenters++;
  U layer[2][129]{},seen[2];int d[2];for(int rev=0;rev<2;rev++){U f=bit(s),v=f;layer[rev][0]=f;int l=0;while((f=step(f,g,rev)&~v)){v|=f;layer[rev][++l]=f;if(l>=threshold){source=rev?first(f):s;return l;}}d[rev]=l;seen[rev]=v;best=max(best,l);}
  int cap[2]={threshold-1-d[0],threshold-1-d[1]};
  for(int dir=0;dir<2;dir++){U&pending=dir?cols:rows;U*covered=dir?coveredC:coveredR;U back=0;for(int j=0;j<=min(cap[dir],d[dir^1]);j++)back|=layer[dir^1][j];U cut=pending&seen[dir]&back;
   if(pop(seen[dir])>=N-threshold)cut=pending&back;
   else{U q=pending&back&~cut;while(q){int x=first(q);q&=q-1;covered[x]|=seen[dir];if(pop(covered[x])>=N-threshold||(covered[x]&bit(x)))cut|=bit(x);}}
   centerExcluded+=pop(cut);pending&=~cut;
  }
 }
 return best;}
using P=array<int,14>;
struct Topo{vector<pair<int,int>>edges;vector<P>gens;};
long long rawmatch=0,canonmatch=0,connectedmatch=0,orientation=0,cold=0,checked=0;int best=0;
int main(){mt19937_64 r(21892);n=7;N=128;full=~U(0);for(int p=0;p<14;p++)for(int x=0;x<N;x++)if((x>>(p/2)&1)==p%2)T[p]|=bit(x);for(int e=0;e<14;e++)OLD[e]=T[e^1];long long cnt=0;
 for(int it=0;it<20000;it++){Mask g{};for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(p!=e&&r()%100<20)g[e]|=T[p]&OLD[e];int D[128],actual=0;for(int a=0;a<N;a++)actual=max(actual,distances(g,a,D));int L=1+r()%54,s=-1;int d=centersearch(g,L,s);assert((d>=L)==(actual>=L));if(d>=L){assert(s>=0);assert(distances(g,s,D)>=d);}cnt++;}
 cout<<"PASS "<<cnt<<" independent exact threshold classifications; centers "<<actualCenters<<" skips "<<centerExcluded<<endl;
}
