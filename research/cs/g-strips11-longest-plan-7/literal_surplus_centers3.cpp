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
int centersearch(Mask const&g,int threshold,int&source){U pending=full,covered[128]{},degree[4]{};auto add=[&](U z){for(int i=0;i<4;i++){U c=degree[i]&z;degree[i]^=z;z=c;}};for(int e=0;e<14;e++){add(g[e]);int sh=1<<(e/2);add(e%2?g[e]<<sh:g[e]>>sh);}int best=0;while(pending){U choice=pending;for(int i=3;i>=0;i--)if(choice&degree[i])choice&=degree[i];int s=first(choice);U f=bit(s),seen=f;int d=0;while((f=step(f,g)&~seen)){seen|=f;d++;}actualCenters++;best=max(best,d);if(d>=threshold){source=s;return d;}
 int cap=threshold-1-d;U back=bit(s),bf=back;for(int t=0;t<cap;t++){bf=step(bf,g,true)&~back;if(!bf)break;back|=bf;}
 U cut=pending&seen&back;
 // A union of forward-reachable sets is forward closed. If the
 // complement has at most threshold states, every route to a goal
 // outside the covered union can stay in that complement and be
 // shortened to <=threshold-1 edges.
 if(pop(seen)>=N-threshold)cut=pending&back;
 else{U q=pending&back&~cut;while(q){int x=first(q);q&=q-1;covered[x]|=seen;if(pop(covered[x])>=N-threshold||(covered[x]&bit(x)))cut|=bit(x);}}
 centerExcluded+=pop(cut)-1;pending&=~cut;
 }return best;}
using P=array<int,14>;
struct Topo{vector<pair<int,int>>edges;vector<P>gens;};
long long rawmatch=0,canonmatch=0,connectedmatch=0,orientation=0,cold=0,checked=0;int best=0;
int main(int argc,char**argv){
 ifstream f(argv[1]);int nt;f>>n>>nt;L=argc>2?atoi(argv[2]):51;bool countonly=argc>3?atoi(argv[3]):0,canonical=argc>4?atoi(argv[4]):1;int pbegin=argc>5?atoi(argv[5]):0,pend=argc>6?atoi(argv[6]):nt;pend=min(pend,nt);
 N=1<<n;full=N==128?~U(0):(bit(N)-1);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 vector<Topo>tops(nt);for(auto& t:tops){int m,g;f>>m>>g;t.edges.resize(m);t.gens.resize(g);for(auto&[a,b]:t.edges)f>>a>>b;for(auto&x:t.gens)for(int i=0;i<2*n;i++)f>>x[i];}
 auto start=chrono::steady_clock::now();
 for(int pi=pbegin;pi<pend;pi++){auto &top=tops[pi];auto&E=top.edges;auto&gens=top.gens;P mate{},var{},sgn{};mate.fill(-1);
  long long rm0=rawmatch,cm0=canonmatch,co0=connectedmatch,ch0=checked,or0=orientation;int local=0;
  auto iscanon=[&](){if(!canonical)return true;for(const P&g:gens){P q;for(int i=0;i<2*n;i++)q[g[i]]=g[mate[i]];for(int i=0;i<2*n;i++){if(q[i]<mate[i])return false;if(q[i]>mate[i])break;}}return true;};
  auto process=[&](){
   rawmatch++; if(!iscanon())return false;canonmatch++;orientation+=N;if(countonly)return false;
   Node node;Mask g{};for(auto [i,j]:E){int p=2*var[i]+sgn[i],e=2*var[j]+sgn[j];node.a[e]|=1<<p;g[e]|=T[p]&OLD[e];}
   int D[128];
   auto positive=[&](int a){int v=distances(g,a,D);if(v<L)return false;int goal=0;while(D[goal]!=v)goal++;Node conv;for(int p=0;p<2*n;p++)for(int e=0;e<2*n;e++)if(node.a[e]>>p&1){int p2=p^(a>>(p/2)&1),e2=e^(a>>(e/2)&1);conv.a[e2]|=1<<p2;}output(conv,goal^a,v);return true;};
   if(n==7&&L==51){int a=-1;int d=centersearch(g,L,a);checked+=N;local=max(local,d);if(d>best){best=d;cout<<"BEST "<<best<<" topology "<<pi<<" covered "<<checked<<endl;}if(d>=L&&positive(a))return true;return false;}
   for(int a=0;a<N;){int d;if(n==7){d=batch_start(g,a);checked+=8;}else{d=distances(g,a,D);checked++;}
    local=max(local,d);if(d>best){best=d;cout<<"BEST "<<best<<" topology "<<pi<<" checked "<<checked<<endl;}
    if(d>=L)for(int j=0;j<(n==7?8:1);j++)if(positive(a+j))return true;
    a+=n==7?8:1;
   }
   return false;
  };
  auto rec=[&](auto&&self,int used,int k)->bool{
   if(k==n)return process();
   int a=0;while(used>>a&1)a++;
   for(int b=a+1;b<2*n;b++)if(!(used>>b&1)){mate[a]=b;mate[b]=a;var[a]=var[b]=k;sgn[a]=0;sgn[b]=1;if(self(self,used|(1<<a)|(1<<b),k+1))return true;}return false;};
  if(rec(rec,0,0))return 0;
  cout<<"PART "<<pi<<" rawmatch "<<rawmatch-rm0<<" canonicalmatch "<<canonmatch-cm0<<" orientations "<<orientation-or0<<" evaluated "<<checked-ch0<<" best "<<local<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"DONE topologies "<<pbegin<<" "<<pend<<" rawmatch "<<rawmatch<<" canonicalmatch "<<canonmatch<<" orientations "<<orientation<<" evaluated "<<checked<<" observed best "<<best<<" centers "<<actualCenters<<" skips "<<centerExcluded<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
