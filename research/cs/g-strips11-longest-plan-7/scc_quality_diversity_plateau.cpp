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

// Quality-diversity constructive search, preserve near-record designs from
// different literal SCC/complement-coupling classes instead of a single peak.
struct Elite{int d,far;Node a;};
void canonicalize(Node&a){for(int e=0;e<14;e++){a.a[e]&=~(1u<<e);bool un=a.a[e]>>(e^1)&1;for(int j=0;j<7;j++)un|=(a.a[e]>>(2*j)&3)==3;if(un)a.a[e]=1u<<(e^1);}}
uint64_t category(Node const&a,bool&acyclic){int R[14]{};for(int i=0;i<14;i++)R[i]=1<<i;for(int e=0;e<14;e++){unsigned p=a.a[e]&~(1u<<(e^1));while(p){int j=__builtin_ctz(p);p&=p-1;R[j]|=1<<e;}}
 for(int k=0;k<14;k++)for(int i=0;i<14;i++)if(R[i]>>k&1)R[i]|=R[k];
 int seen=0,id[14]{},counts[15]{},cyc=0,ns=0;
 for(int i=0;i<14;i++)if(!(seen>>i&1)){int m=0;for(int j=0;j<14;j++)if((R[i]>>j&1)&&(R[j]>>i&1)){m|=1<<j;id[j]=ns;}ns++;seen|=m;int k=__builtin_popcount((unsigned)m);counts[k]++;if(k>1)cyc+=k;}
 int internal=0,cross=0;for(int i=0;i<14;i+=2)internal+=id[i]==id[i+1];for(int e=0;e<14;e++){unsigned q=a.a[e]&~(1u<<(e^1));while(q){int p=__builtin_ctz(q);q&=q-1;cross+=id[p]!=id[e];}}
 uint64_t h=0;for(int k=1;k<=14;k++)for(int c=0;c<counts[k];c++)h=(h<<4)|k;
 acyclic=cyc==0;return (h*1315423911u)^(uint64_t(internal)<<40)^(uint64_t(min(cross,8))<<44)^(uint64_t(counta(a)/3)<<48);
}
Node transform(Node const&a,array<int,14>const&p){Node b;for(int e=0;e<14;e++)for(int g=0;g<14;g++)if(a.a[e]>>g&1)b.a[p[e]]|=1u<<p[g];canonicalize(b);return b;}
Node aligned(Node const&a,Node const&b,mt19937_64&r){Node best=b;int score=-1;for(int z=0;z<16;z++){array<int,7>v;iota(v.begin(),v.end(),0);if(z)shuffle(v.begin(),v.end(),r);array<int,14>p;for(int i=0;i<7;i++){int q=z?r()%2:0;p[2*i]=2*v[i]+q;p[2*i+1]=p[2*i]^1;}auto c=transform(b,p);int s=0;for(int e=0;e<14;e++)s+=__builtin_popcount((unsigned)(a.a[e]&c.a[e]));if(s>score){best=c;score=s;}}return best;}
int main(int argc,char**argv){n=7;N=128;L=51;full=~U(0);for(int p=0;p<14;p++)for(int u=0;u<128;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];int seed=atoi(argv[1]),attempts=atoi(argv[2]),seconds=atoi(argv[3]);mt19937_64 rng(seed);auto t0=chrono::steady_clock::now();
 unordered_map<uint64_t,Elite>E;vector<Node>input;unordered_set<string>seen;vector<uint64_t>keys;vector<Node>top;int best=0;long long tested=0,improve=0,skip=0,dups=0,ties=0;vector<Node>peaks;
 for(int x=4;x<argc;x++){Node a;ifstream f(argv[x]);int p,e;while(f>>p>>e)a.a[e]|=1u<<p;canonicalize(a);input.push_back(a);}
 auto eval=[&](Node a){canonicalize(a);bool ac=false;uint64_t h=category(a,ac);if(ac){skip++;return false;}auto m=masks(a);if(!seen.insert(effectivekey(m)).second){dups++;return false;}tested++;int d=diameter(m),far=0;if(d>=45){for(int s=0;s<128;s++){int D[128];distances(m,s,D);for(int z=0;z<128;z++)far+=(D[z]!=255&&D[z]>=d-3);}}
 auto it=E.find(h);if(it==E.end()||d>it->second.d||(d==it->second.d&&(far>it->second.far||rng()%8==0))){if(it==E.end())keys.push_back(h);E[h]={d,far,a};improve++;}
 if(d>=49){ties++;if(peaks.size()<128)peaks.push_back(a);else if(rng()%4==0)peaks[rng()%peaks.size()]=a;if(ties%50==1){ofstream f("diversity-peak-"+to_string(seed)+"-"+to_string(ties)+".rules");for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(a.a[e]>>p&1)f<<p<<" "<<e<<'\n';}}
  if(d>best){best=d;int ss=0,zz=0,D[128];for(int s=0;s<128;s++)if(distances(m,s,D)==d){ss=s;while(D[zz]!=d)zz++;break;}cout<<"BEST "<<d<<" tested "<<tested<<" classes "<<E.size()<<" rules "<<counta(a)<<" start "<<ss<<" goal "<<zz<<endl;Node b;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(a.a[e]>>p&1)add(b,p^(ss>>(p/2)&1),e^(ss>>(e/2)&1));if(d>=51){output(b,ss^zz,d);return true;}ofstream f("diversity-best-"+to_string(seed)+".rules");for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(b.a[e]>>p&1)f<<p<<" "<<e<<"\n";}
  return false;};
 for(auto a:input)if(eval(a))return 0;
 for(int i=0;i<attempts;i++){if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>seconds)break;if(i%1000==0){vector<pair<int,Node>>q;for(auto&[h,e]:E)q.emplace_back(e.d,e.a);sort(q.begin(),q.end(),[](auto&a,auto&b){return a.first>b.first;});top.clear();for(int j=0;j<min(64,(int)q.size());j++)top.push_back(q[j].second);}
  Node a;if(!peaks.empty()&&rng()%4==0)a=peaks[rng()%peaks.size()];else if((rng()%4==0)&&!keys.empty())a=E[keys[rng()%keys.size()]].a;else if(!top.empty())a=top[rng()%top.size()];else a=input[rng()%input.size()];
  int op=rng()%7;
  if(op==0||op==1){int k=1+rng()%4;while(k--){int e=rng()%14,p=rng()%14;if(e!=p)a.a[e]^=1<<p;}}
  else if(op==2){int e=rng()%14;a.a[e]=0;int k=1+rng()%4;while(k--){int p=rng()%14;if(p!=e)a.a[e]|=1<<p;}}
  else if(op==3){array<int,14>p;iota(p.begin(),p.end(),0);int x=rng()%14,y=rng()%14;swap(p[x],p[y]);a=transform(a,p);}
  else if(op==4&&!keys.empty()){auto b=aligned(a,E[keys[rng()%keys.size()]].a,rng);for(int e=0;e<14;e++)if(rng()%3==0)a.a[e]=b.a[e];}
  else if(op==5){int e=rng()%14;int old=a.a[e];if(old){unsigned b=old;int k=rng()%__builtin_popcount(b);while(k--)b&=b-1;a.a[e]&=~(1u<<__builtin_ctz(b));}a.a[e]|=1u<<(rng()%14);}
  else {int e=rng()%14,p=rng()%14;a.a[e]|=1u<<p;int e2=rng()%14,p2=rng()%14;a.a[e2]^=1u<<p2;}
  if(eval(a))return 0;
  if(i%50000==0)cout<<"PROGRESS attempts "<<i<<" tested "<<tested<<" classes "<<E.size()<<" best "<<best<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"UNKNOWN constructive attempts cap "<<attempts<<" tested "<<tested<<" classes "<<E.size()<<" updates "<<improve<<" peaks49+ "<<ties<<" duplicate "<<dups<<" known DAG skip "<<skip<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
