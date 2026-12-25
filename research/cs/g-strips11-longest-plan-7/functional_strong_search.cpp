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
int centersearch(Mask const&g,int threshold,int&source){U pending=full,covered[128]{};int best=0;while(pending){int s=first(pending);U f=bit(s),seen=f;int d=0;while((f=step(f,g)&~seen)){seen|=f;d++;}actualCenters++;best=max(best,d);if(d>=threshold){source=s;return d;}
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

struct Topo{vector<pair<int,int>>edges;vector<vector<int>>cycles;array<int,14>leaf{};};
long long staticmatch=0,strongmatch=0,checked=0,raw=0;int best=0;
bool strong_state(Mask const&g){for(int rev=0;rev<2;rev++){U f=1,seen=1;while((f=step(f,g,rev)&~seen))seen|=f;if(seen!=full)return false;}return true;}
int main(int argc,char**argv){ifstream f(argv[1]);int litn,nt;f>>litn>>nt;n=litn/2;if(n!=7){cerr<<"threshold proof uses n7 only"<<endl;return 2;}N=128;full=~U(0);L=51;
 for(int p=0;p<14;p++)for(int u=0;u<128;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 vector<Topo>A(nt);for(auto&t:A){int m,k;f>>m>>k;t.edges.resize(m);t.cycles.resize(k);for(auto&[p,e]:t.edges)f>>p>>e;for(auto&c:t.cycles){int k;f>>k;c.resize(k);for(int&v:c)f>>v;}for(int&x:t.leaf)f>>x;}
 int begin=argc>2?atoi(argv[2]):0,end=argc>3?atoi(argv[3]):nt,countonly=argc>4?atoi(argv[4]):1;auto t0=chrono::steady_clock::now();
 for(int ix=begin;ix<min(nt,end);ix++){auto&t=A[ix];if((int)count_if(t.leaf.begin(),t.leaf.end(),[](int x){return x>=0;})+(int)t.cycles.size()>7){cout<<"SKIP "<<ix<<" leaves plus cycles exceed7"<<endl;continue;}if(t.cycles.size()==1&&t.cycles[0].size()==14){cout<<"SKIP "<<ix<<" known balanced permutation class"<<endl;continue;}array<int,14>var{},sgn{},mate{},cycid;cycid.fill(-1);int k=t.cycles.size();vector<int>cm(k),inside(k),cross(k);for(int i=0;i<k;i++)for(int v:t.cycles[i]){cm[i]|=1<<v;cycid[v]=i;}
  long long old=staticmatch,olds=strongmatch,oldc=checked;int local=0;
  auto process=[&](){
   staticmatch++;unsigned vF[7]{},vR[7]{};for(auto[p,e]:t.edges){vF[var[p]]|=1<<var[e];vR[var[e]]|=1<<var[p];}
   for(auto V:{vF,vR}){unsigned f=1,seen=1;while(f){unsigned z=0;while(f){int u=__builtin_ctz(f);f&=f-1;z|=V[u];}f=z&~seen;seen|=f;}if(seen!=127)return false;}
   Mask g{};Node A;for(auto[p,e]:t.edges){int x=2*var[p]+sgn[p],y=2*var[e]+sgn[e];A.a[y]|=1<<x;g[y]|=T[x]&OLD[y];}
   if(!strong_state(g))return false;strongmatch++;if(countonly)return false;
   int s=-1,d=centersearch(g,L,s);checked+=N;local=max(local,d);if(d>best){best=d;cout<<"BEST "<<best<<" topology "<<ix<<" strong "<<strongmatch<<endl;}
   if(d>=L){int D[128],v=distances(g,s,D),goal=0;while(D[goal]!=v)goal++;Node conv;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(A.a[e]>>p&1)add(conv,p^(s>>(p/2)&1),e^(s>>(e/2)&1));output(conv,goal^s,v);return true;}return false;
  };
  auto rec=[&](auto&&self,int used,int j)->bool{
   if(j==7)return process();int a=0;while(used>>a&1)a++;int twin=0;
   for(int b=a+1;b<14;b++)if(!(used>>b&1)){
    if(t.leaf[a]>=0&&t.leaf[b]>=0)continue; // proper source variable-SCC exists
    if(t.leaf[b]>=0){int p=t.leaf[b];if(twin>>p&1)continue;twin|=1<<p;} // sound leaf-twin symmetry
    int ca=cycid[a],cb=cycid[b],z=used|(1<<a)|(1<<b);
    if(ca>=0&&ca==cb)inside[ca]++;else{if(ca>=0)cross[ca]++;if(cb>=0)cross[cb]++;}
    bool ok=true;for(int i=0;i<k;i++)if((z&cm[i])==cm[i]&&(!inside[i]||!cross[i])){ok=false;break;}
    if(ok){mate[a]=b;mate[b]=a;var[a]=var[b]=j;sgn[a]=0;sgn[b]=1;if(self(self,z,j+1))return true;}
    if(ca>=0&&ca==cb)inside[ca]--;else{if(ca>=0)cross[ca]--;if(cb>=0)cross[cb]--;}
   }return false;
  };
  if(rec(rec,0,0))return 0;
  cout<<"PART "<<ix<<" static "<<staticmatch-old<<" strong "<<strongmatch-olds<<" evaluated "<<checked-oldc<<" observed "<<local<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"DONE static "<<staticmatch<<" strong "<<strongmatch<<" evaluated "<<checked<<" observed best "<<best<<" centers "<<actualCenters<<" skips "<<centerExcluded<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
