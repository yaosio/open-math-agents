// Positive witness search over inclusion-minimal realizations of fixed
// reachability signatures. No negative claim from heuristic samples.
// Preserve exact signature by SCC spanning trees + condensation covers.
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

using Reach=array<U,128>;
U flood(Mask const&g,int s,bool rev=false,U within=~U(0)){U f=bit(s),r=f;while((f=step(f,g,rev)&within&~r))r|=f;return r;}
Reach closure(Mask const&g){Reach r;for(int s=0;s<128;s++)r[s]=flood(g,s);return r;}
struct Signature{
 Reach R;vector<U>C;array<int,128>id;vector<pair<int,int>>covers;
 Signature(Mask const&g):R(closure(g)){id.fill(-1);for(int s=0;s<128;s++)if(id[s]<0){U a=0;for(int t=0;t<128;t++)if((R[s]&bit(t))&&(R[t]&bit(s))){id[t]=C.size();a|=bit(t);}C.push_back(a);}
  for(int i=0;i<(int)C.size();i++)for(int j=0;j<(int)C.size();j++)if(i!=j&&(R[first(C[i])]&C[j])){bool cover=true;for(int k=0;k<(int)C.size();k++)if(k!=i&&k!=j&&(R[first(C[i])]&C[k])&&(R[first(C[k])]&C[j])){cover=false;break;}if(cover)covers.emplace_back(i,j);}
 }
 bool witness(Mask const&g,Mask&w)const{
  w={};
  for(U c:C){if(pop(c)==1)continue;int s=first(c);
   for(int rev=0;rev<2;rev++){U f=bit(s),seen=f;while(true){U q=step(f,g,rev)&c&~seen;if(!q)break;U z=q;
    while(z){int v=first(z);z&=z-1;bool found=false;for(int i=0;i<7;i++){int u=v^(1<<i);if(!(f&bit(u)))continue;int src=rev?v:u,dst=rev?u:v,e=2*i+(dst>>i&1);if(g[e]&bit(src)){w[e]|=bit(src);found=true;break;}}assert(found);}
    seen|=q;f=q;
   }if(seen!=c)return false;}
  }
  for(auto[i,j]:covers){bool found=false;for(int e=0;e<14;e++){int z=1<<(e/2);U a=C[i]&g[e]&(e%2?C[j]>>z:C[j]<<z);if(a){w[e]|=bit(first(a));found=true;break;}}if(!found)return false;}
  return true;
 }
};
struct Stat{long long cheap=0,full=0,reject=0;};
Node thin2(Node a,vector<pair<int,int>>const&acts,Signature const&R,Stat&st,bool naive=false){
 auto g=masks(a);Mask wit;assert(R.witness(g,wit));
 for(auto[p,e]:acts){if(!(a.a[e]>>p&1))continue;unsigned old=a.a[e];a.a[e]&=~(1u<<p);U m=0;for(unsigned b=a.a[e];b;b&=b-1)m|=T[__builtin_ctz(b)];m&=OLD[e];U prev=g[e];g[e]=m;
  if(!naive&&!(wit[e]&~m)){st.cheap++;continue;}
  st.full++;Mask w;bool valid=naive?closure(g)==R.R:R.witness(g,w);if(valid){if(!naive)wit=w;}else{st.reject++;g[e]=prev;a.a[e]=old;}
 }
 return a;
}
Node readrules(string f){Node a;ifstream in(f);int p,e;while(in>>p>>e)a.a[e]|=1u<<p;return a;}
vector<pair<int,int>> acts(Node const&a){vector<pair<int,int>>v;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(a.a[e]>>p&1)v.emplace_back(p,e);return v;}
int main(int argc,char**argv){n=7;N=128;full=~U(0);L=51;for(int p=0;p<14;p++)for(int u=0;u<128;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 string f=argv[1];Node top=readrules(f),guide=readrules(argv[2]);Signature R(masks(top));int attempts=atoi(argv[3]),seconds=atoi(argv[4]),seed=atoi(argv[5]),mode=atoi(argv[6]);mt19937_64 rng(seed);auto t0=chrono::steady_clock::now();Stat st;
 auto all=acts(top);cout<<"template "<<f<<" rules "<<all.size()<<" SCC "<<R.C.size()<<" covers "<<R.covers.size()<<endl;
 if(mode<0){vector<vector<pair<int,int>>>orders;for(int i=0;i<100;i++){auto v=all;shuffle(v.begin(),v.end(),rng);orders.push_back(v);}vector<Node>a;Stat x,y;auto t=chrono::steady_clock::now();for(auto&v:orders)a.push_back(thin2(top,v,R,x,true));double sec=chrono::duration<double>(chrono::steady_clock::now()-t).count();t=chrono::steady_clock::now();for(int i=0;i<100;i++){auto b=thin2(top,orders[i],R,y);assert(b.a==a[i].a);assert(closure(masks(b))==R.R);for(auto[p,e]:acts(b)){auto c=b;c.a[e]&=~(1u<<p);assert(closure(masks(c))!=R.R);}}cout<<"CONTROL 100 exact match + inclusion-minimality; naive "<<sec<<" fast incl independent checks "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" cheap "<<y.cheap<<" certificate checks "<<y.full<<endl;return 0;}
 vector<pair<int,Node>>pool;unordered_set<string>seen;int best=0;long long tested=0;for(int it=0;it<attempts;it++){if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>seconds)break;Node A=top;bool bias=rng()%4==0;
  if(!pool.empty()&&mode&&rng()%4){A=pool[rng()%pool.size()].second;if(mode>=2&&rng()%3==0){auto b=pool[rng()%pool.size()].second;for(int e=0;e<14;e++)A.a[e]|=b.a[e];}
   int k=1+rng()%12;while(k--){auto[p,e]=all[rng()%all.size()];A.a[e]|=1u<<p;}}
  auto v=acts(A);shuffle(v.begin(),v.end(),rng);if(bias)stable_partition(v.begin(),v.end(),[&](auto z){return !(guide.a[z.second]>>z.first&1);});
  A=thin2(A,v,R,st);auto g=masks(A);if(!seen.insert(effectivekey(g)).second)continue;tested++;int d=diameter(g);
  if(d>best){best=d;int mx=0,sbest=0,goal=0;for(int s=0;s<128;s++){int D[128];int q=distances(g,s,D);if(q>mx){mx=q;sbest=s;goal=0;while(D[goal]!=q)goal++;}}assert(mx==d);assert(closure(g)==R.R);cout<<"BEST "<<d<<" unique "<<tested<<" start "<<sbest<<" goal "<<goal<<" rules "<<counta(A)<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;Node conv;for(auto[p,e]:acts(A))add(conv,p^(sbest>>(p/2)&1),e^(sbest>>(e/2)&1));if(d>=51){output(conv,goal^sbest,d);return 0;}ofstream o("reach-minimal-best-"+to_string(seed)+".rules");for(auto[p,e]:acts(conv))o<<p<<" "<<e<<"\n";}
  if(mode&&(pool.size()<64||d>=pool.back().first)){pool.emplace_back(d,A);sort(pool.begin(),pool.end(),[](auto&a,auto&b){return a.first>b.first;});if(pool.size()>64)pool.pop_back();}
  if(tested%5000==0)cout<<"unique "<<tested<<" best "<<best<<" cheap "<<st.cheap<<" full "<<st.full<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"UNKNOWN heuristic unique "<<tested<<" best "<<best<<" cheap "<<st.cheap<<" full "<<st.full<<" reject "<<st.reject<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
