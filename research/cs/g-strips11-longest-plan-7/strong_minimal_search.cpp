// Heuristic positive search in a class skipped by rare-graph thinning:
// start with strongly connected graphs, thin to inclusion-minimal strong
// rule sets, then mutate/crossover and re-minimize while preserving ALL
// reachability. No negative inference from sampling.
#define main prefix_main
#include "prefix_collect.cpp"
#undef main
#include <immintrin.h>
using V=__m512i;
template<int S> inline void rs(V &l,V &h,V fl,V fh,V ml,V mh){V a=fl&ml,b=fh&mh;if constexpr(S==64)l=l|b;else{l=l|_mm512_srli_epi64(a,S)|_mm512_slli_epi64(b,64-S);h=h|_mm512_srli_epi64(b,S);}}
template<int S> inline void ls(V &l,V &h,V fl,V fh,V ml,V mh){V a=fl&ml,b=fh&mh;if constexpr(S==64)h=h|a;else{h=h|_mm512_slli_epi64(b,S)|_mm512_srli_epi64(a,64-S);l=l|_mm512_slli_epi64(a,S);}}
int diameter(Mask const&g){V ml[14],mh[14];for(int e=0;e<14;e++){ml[e]=_mm512_set1_epi64((uint64_t)g[e]);mh[e]=_mm512_set1_epi64((uint64_t)(g[e]>>64));}int best=0;
 for(int first=0;first<128;first+=8){alignas(64)uint64_t l[8]{},h[8]{};for(int j=0;j<8;j++){int u=first+j;if(u<64)l[j]=1ULL<<u;else h[j]=1ULL<<(u-64);}V sl=_mm512_load_si512(l),sh=_mm512_load_si512(h),fl=sl,fh=sh;int d=0;
  while(true){V lo=_mm512_setzero_si512(),hi=lo;
  #define STEP(I,Z) rs<Z>(lo,hi,fl,fh,ml[2*I],mh[2*I]);ls<Z>(lo,hi,fl,fh,ml[2*I+1],mh[2*I+1]);
  STEP(0,1) STEP(1,2) STEP(2,4) STEP(3,8) STEP(4,16) STEP(5,32) STEP(6,64)
  #undef STEP
  fl=_mm512_andnot_si512(sl,lo);fh=_mm512_andnot_si512(sh,hi);if(!(_mm512_test_epi64_mask(fl,fl)|_mm512_test_epi64_mask(fh,fh)))break;sl=sl|fl;sh=sh|fh;d++;
  }best=max(best,d);
 }return best;
}
bool strong(Mask const&m){for(int rev=0;rev<2;rev++){U f=1,seen=1;while((f=step(f,m,rev)&~seen))seen|=f;if(seen!=full)return false;}return true;}
Node thin(Node a,mt19937_64&r,long long&tried,long long&deleted){auto g=masks(a);vector<pair<int,int>>act;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(a.a[e]>>p&1)act.emplace_back(p,e);shuffle(act.begin(),act.end(),r);
 for(auto[p,e]:act){unsigned old=a.a[e];a.a[e]&=~(1<<p);U m=0;for(unsigned b=a.a[e];b;b&=b-1)m|=T[__builtin_ctz(b)];m&=OLD[e];if(m==g[e]){deleted++;continue;}U q=g[e];g[e]=m;tried++;if(strong(g))deleted++;else{g[e]=q;a.a[e]=old;}}
 return a;
}
string effectivekey(Mask const&g){return string((char*)g.data(),sizeof(g));}
int main(int argc,char**argv){n=7;N=128;full=~U(0);L=51;for(int p=0;p<14;p++)for(int u=0;u<128;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];uint64_t seed=argc>1?stoull(argv[1]):5;int seconds=argc>2?atoi(argv[2]):120,mode=argc>3?atoi(argv[3]):0,attempts=argc>4?atoi(argv[4]):100000;mt19937_64 rng(seed);auto t0=chrono::steady_clock::now();
 vector<pair<int,Node>>pool;unordered_set<string>seen;long long tested=0,tried=0,deleted=0,strongn=0;int best=0;long long sumrules=0;
 for(int it=0;it<attempts;it++){if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>seconds)break;Node A;
  if(pool.empty()||mode==0||rng()%4==0){int q=30+rng()%61;for(int e=0;e<14;e++)for(int j=0;j<7;j++)if(j!=e/2&&rng()%100<q)A.a[e]|=1<<(2*j+rng()%2);if(rng()%16==0)for(int e=0;e<14;e++)A.a[e]=((1u<<14)-1)^(1<<e);if(!strong(masks(A)))continue;}
  else{int q=rng()%pool.size();A=pool[q].second;if(mode>=2&&rng()%4==0){int k=rng()%pool.size();for(int e=0;e<14;e++)A.a[e]|=pool[k].second.a[e];}
   int k=1+rng()%8;for(int j=0;j<k;j++){int e=rng()%14,p=rng()%14;if(p!=e)A.a[e]|=1<<p;}}
  strongn++;A=thin(A,rng,tried,deleted);auto g=masks(A);string key=effectivekey(g);if(!seen.insert(key).second)continue;tested++;sumrules+=counta(A);int d=diameter(g);
  if(d>best){best=d;int maxd=0,sbest=0,goal=0;for(int s=0;s<128;s++){int D[128];int q=distances(g,s,D);if(q>maxd){maxd=q;sbest=s;goal=0;while(D[goal]!=q)goal++;}}assert(maxd==d);cout<<"BEST "<<best<<" nodes "<<tested<<" rawrules "<<counta(A)<<" start "<<sbest<<" goal "<<goal<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;Node conv;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(A.a[e]>>p&1)add(conv,p^(sbest>>(p/2)&1),e^(sbest>>(e/2)&1));if(d>=51){output(conv,goal^sbest,d);return 0;}ofstream out("strong-minimal-best-"+to_string(seed)+".rules");for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(conv.a[e]>>p&1)out<<p<<" "<<e<<"\n";}
  if(mode){if(pool.size()<64||d>=pool.back().first){pool.emplace_back(d,A);sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.first>b.first;});if(pool.size()>64)pool.pop_back();}}
  if(tested%5000==0)cout<<"tried "<<it+1<<" strong "<<strongn<<" unique "<<tested<<" best "<<best<<" mean rules "<<double(sumrules)/tested<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"UNKNOWN heuristic strong "<<strongn<<" unique "<<tested<<" best "<<best<<" guard checks "<<tried<<" removed "<<deleted<<" mean rules "<<(tested?double(sumrules)/tested:0)<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
