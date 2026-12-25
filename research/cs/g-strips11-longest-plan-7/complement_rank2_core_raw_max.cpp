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



struct Cfg{Node a;Mask m;bool cycle,multi;};
struct Topo{unsigned long long count,raw;int cycle;vector<vector<int>>B;};
vector<Cfg> configs(vector<int>const&B){
 int k=B.size();vector<vector<unsigned>>opts(k);
 for(int i=0;i<k;i++){
  int e=B[i];for(int m=0;m<(1<<k);m++){unsigned q=0;bool valid=true;for(int j=0;j<k;j++)if(m>>j&1){int p=B[j];if(p/2==e/2||q>>(p^1)&1){valid=false;break;}q|=1<<p;}
   if(valid)opts[i].push_back(q);}
  opts[i].push_back(1u<<(e^1));
 }
 vector<Cfg>out;Node a;
 auto rec=[&](auto&&self,int i)->void{if(i<k){for(auto q:opts[i]){a.a[B[i]]=q;self(self,i+1);}return;}
  int ds[14],R[14]{};iota(ds,ds+14,0);auto root=[&](int x){while(ds[x]!=x)x=ds[x];return x;};
  bool multi=false;for(int e:B){unsigned q=a.a[e]&~(1u<<(e^1));multi|=__builtin_popcount(q)>=2;while(q){int p=__builtin_ctz(q);q&=q-1;ds[root(p)]=root(e);R[p]|=1<<e;}}
  
  for(int p:B)for(int e:B)if(R[e]>>p&1)R[e]|=R[p];bool cyc=false;for(int e:B)cyc|=bool(R[e]>>e&1);
  out.push_back({a,masks(a),cyc,multi});
 };rec(rec,0);return out;
}

int main(int argc,char**argv){ifstream f(argv[1]);int nT;f>>n>>nT;N=1<<n;full=N==128?~U(0):bit(N)-1;L=51;
 for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 long long count=0;int best=0;int by[15][2]{};long long nby[15][2]{};bool category=argc>4&&atoi(argv[4]);auto t=chrono::steady_clock::now();
 int begin=argc>2?atoi(argv[2]):0,end=argc>3?min(nT,atoi(argv[3])):nT;
 for(int i=0;i<nT;i++){unsigned long long expect;int k;f>>expect>>k;vector<vector<int>>B(k);for(auto&b:B){int d;f>>d;b.resize(d);for(int&e:b)f>>e;}
  if(i<begin||i>=end)continue;vector<vector<Cfg>>A;unsigned long long c=1;for(auto&b:B){auto q=configs(b);c*=q.size();A.push_back(move(q));}assert(c==expect);Node node;Mask M{};long long old=count;
  auto rec=[&](auto&&self,int d)->void{
   if(d==(int)A.size()){count++;int u=0,strong=0;if(category){for(int e=0;e<2*n;e++)u+=bool(node.a[e]>>(e^1)&1);strong=1;for(int rev=0;rev<2;rev++){U f=1,seen=1;while((f=step(f,M,rev)&~seen))seen|=f;if(seen!=full){strong=0;break;}}nby[u][strong]++;}
 int &m=category?by[u][strong]:best;while(true){int start=-1,x=centersearch(M,m+1,start);if(x<=m)break;m=x;best=max(best,m);cout<<"BEST "<<m<<" u "<<u<<" strong "<<strong<<" type "<<i<<" graph "<<count<<endl;}return;}
   for(auto&q:A[d]){for(int e:B[d]){M[e]=q.m[e];node.a[e]=q.a.a[e];}self(self,d+1);}
  };rec(rec,0);assert(count-old==expect);cout<<"PART "<<i<<" graphs "<<expect<<" exact max so far "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"DONE n "<<n<<" types "<<nT<<" graphs "<<count<<" exact max "<<best<<" centers "<<actualCenters<<" skips "<<centerExcluded<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 if(category)for(int u=0;u<=2*n;u++)cout<<"CATEGORY "<<u<<" weak "<<nby[u][0]<<" "<<by[u][0]<<" strong "<<nby[u][1]<<" "<<by[u][1]<<endl;
}
