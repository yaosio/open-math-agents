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
 for(int e=0;e<2*n;e++){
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

int batch_start(const Mask&g,int first){V ml[14],mh[14];for(int e=0;e<2*n;e++){ml[e]=_mm512_set1_epi64((uint64_t)g[e]);mh[e]=_mm512_set1_epi64((uint64_t)(g[e]>>64));}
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



int goalcenter(Mask const&g,U pending,int threshold,int&target){
 int best=0;U covered[128]{};
 while(pending){int s=first(pending);U f=bit(s),seen=f;int d=0;while((f=step(f,g,true)&~seen)){seen|=f;d++;}actualCenters++;best=max(best,d);if(d>=threshold){target=s;return d;}
 int cap=threshold-1-d;U back=bit(s),bf=back;for(int t=0;t<cap;t++){bf=step(bf,g)&~back;if(!bf)break;back|=bf;}
 U cut=pending&seen&back;
 if(pop(seen)>=N-threshold)cut=pending&back;
 else{U q=pending&back&~cut;while(q){int x=first(q);q&=q-1;covered[x]|=seen;if(pop(covered[x])>=N-threshold||(covered[x]&bit(x)))cut|=bit(x);}}
 centerExcluded+=pop(cut)-1;pending&=~cut;
 }return best;
}
struct Cfg{Node a;Mask m;bool cycle,multi,uncond;U goalok;array<U,4>mono;array<array<uint8_t,128>,6>cap;};
unsigned bridgeMask;
struct Topo{unsigned long long count;int threshold;unsigned W;vector<pair<int,int>>cuts;vector<vector<int>>B;};
vector<Cfg> configs(vector<int>const&B){
 int k=B.size();assert(k<=6);vector<vector<unsigned>>opts(k);
 for(int i=0;i<k;i++){
  int e=B[i];for(int m=0;m<(1<<k);m++){unsigned q=0;bool valid=true;for(int j=0;j<k;j++)if(m>>j&1){int p=B[j];if(p/2==e/2||q>>(p^1)&1){valid=false;break;}q|=1<<p;}
   if(valid&&(!(bridgeMask>>(e/2)&1)||__builtin_popcount(q)<=1))opts[i].push_back(q);}
  opts[i].push_back(1u<<(e^1));
 }
 vector<Cfg>out;Node a;
 auto rec=[&](auto&&self,int i)->void{if(i<k){for(auto q:opts[i]){a.a[B[i]]=q;self(self,i+1);}return;}
  int ds[14],R[14]{};iota(ds,ds+14,0);auto root=[&](int x){while(ds[x]!=x)x=ds[x];return x;};
  bool multi=false;for(int e:B){unsigned q=a.a[e]&~(1u<<(e^1));multi|=__builtin_popcount(q)>=2;while(q){int p=__builtin_ctz(q);q&=q-1;ds[root(p)]=root(e);R[p]|=1<<e;}}
  
  int x=root(B[0]);for(int e:B)if(root(e)!=x)return;
  for(int p:B)for(int e:B)if(R[e]>>p&1)R[e]|=R[p];bool cyc=false;for(int e:B)cyc|=bool(R[e]>>e&1);
  bool uncond=false;U goalok=0;array<U,4>mono{};array<array<uint8_t,128>,6>cap{};for(int e:B)uncond|=bool(a.a[e]>>(e^1)&1);
  for(int g=0;g<N;g++){
   int term=0;for(int i=0;i<n;i++)term|=1<<(2*i+(g>>i&1));bool ok=true;int count=0;
   for(int e:B){if(term>>e&1){if(!a.a[e]){ok=false;break;}}
    else if(!a.a[e]||!(R[e]&term))count++;
   }
   for(int i=0;i<k;i++){int e=B[i],t=__builtin_popcount((unsigned)((R[e]|(1<<e))&term));cap[i][g]=!a.a[e]||!t?0:(R[e]>>e&1)?51:t;if(bridgeMask>>(e/2)&1)cap[i][g]=min((uint8_t)1,cap[i][g]);if(cap[i][g]<__builtin_popcount(a.a[e]))ok=false;}
   if(ok){goalok|=bit(g);for(int k=0;k<min(4,count);k++)mono[k]|=bit(g);}
  }
  out.push_back({a,masks(a),cyc,multi,uncond,goalok,mono,cap});
 };rec(rec,0);return out;
}
struct Auto{array<int,14>inv;array<uint16_t,1<<14>m;};
vector<Auto> automorphisms(Topo const&t){
 int bin[14];for(int i=0;i<(int)t.B.size();i++)for(int e:t.B[i])bin[e]=i;
 vector<int>P(n); iota(P.begin(),P.end(),0);vector<Auto> out;
 do{for(int flips=0;flips<N;flips++){
  int forward[14],to[14],from[14];iota(forward,forward+14,0);fill(to,to+14,-1);fill(from,from+14,-1);bool ok=true,ident=true;
  for(int e=0;e<2*n;e++){
   int f=2*P[e/2]+((e%2)^(flips>>(e/2)&1));forward[e]=f;ident&=e==f;
   int a=bin[e],b=bin[f];
   if((to[a]>=0&&to[a]!=b)||(from[b]>=0&&from[b]!=a)){ok=false;break;}to[a]=b;from[b]=a;
  }
  if(!ok||ident)continue;
  Auto a;for(int e=0;e<14;e++)a.inv[forward[e]]=e;a.m[0]=0;
  for(int q=1;q<(1<<14);q++)a.m[q]=a.m[q&(q-1)]|(1<<forward[__builtin_ctz(q)]);
  out.push_back(move(a));
 }}while(next_permutation(P.begin(),P.end()));return out;
}
bool noncanon(Node const&a,vector<Auto>const&A,unsigned assigned){
 for(auto&g:A){for(int e=0;e<2*n;e++){
  int j=g.inv[e];if(!(assigned>>e&1)||!(assigned>>j&1))break;
  unsigned x=a.a[e],y=g.m[a.a[j]];if(x<y)break;if(x>y)return true;
 }}return false;
}
vector<pair<int,int>> cuts;
U stagebound(U good,const uint8_t*const*cap,vector<pair<int,int>>const&stage){
 U result=0;
 for(int h=0;h<2;h++){
  uint64_t valid=(uint64_t)(good>>(64*h));if(!valid)continue;
  V q[7];for(int i=0;i<n;i++){
   V a=_mm512_loadu_si512(cap[2*i]+64*h),b=_mm512_loadu_si512(cap[2*i+1]+64*h);
   uint64_t g=(uint64_t)(T[2*i+1]>>(64*h));V f=_mm512_mask_blend_epi8(g,a,b),o=_mm512_mask_blend_epi8(g,b,a);
   V m=_mm512_min_epu8(f,o);q[i]=_mm512_add_epi8(m,m);
   q[i]=_mm512_mask_add_epi8(q[i],_mm512_cmpgt_epu8_mask(f,o),q[i],_mm512_set1_epi8(1));
  }
  for(auto[S,cut]:stage){V sum=_mm512_setzero_si512();while(S){int i=__builtin_ctz(S);S&=S-1;sum=_mm512_adds_epu8(sum,q[i]);}valid&=_mm512_cmpgt_epu8_mask(sum,_mm512_set1_epi8(cut));if(!valid)break;}
  result|=U(valid)<<(64*h);
 }
 return result;
}

U boundgoals(U good,const uint8_t*const*cap){return stagebound(good,cap,cuts);}
U refinegoals(U good,const uint8_t*const*cap,Node const&node){
 // For one selected occurrence of a literal p, choose a distinct direct
 // conditional child or charge the final p goal. Thus c_p <=
 // 1[p final]+sum_{p->q} c_q. Both mate counts differ by 0 or 1.
 // Peel variable when one sign has no outgoing edge to remaining signs.
 // This gives an acyclic proof order for simultaneous upper bounds.
 unsigned out[14]{},rem=(1<<(2*n))-1;int order[7],K=0;
 for(int e=0;e<2*n;e++){unsigned r=node.a[e]&~(1u<<(e^1));while(r){int p=__builtin_ctz(r);r&=r-1;out[p]|=1u<<e;}}
 while(rem){int p=-1;for(int e=0;e<2*n;e++)if((rem>>e&1)&&!(rem&out[e])){p=e;break;}if(p<0)break;order[K++]=p;rem&=~(3u<<(2*(p/2)));}
 if(!K)return good;
 U result=0;
 for(int h=0;h<2;h++){
  uint64_t valid=(uint64_t)(good>>(64*h));if(!valid)continue;
  V c[14],terminal[14],adj[14];
  const V one=_mm512_set1_epi8(1);
  for(int e=0;e<2*n;e++){c[e]=_mm512_loadu_si512(cap[e]+64*h);uint64_t mask=(uint64_t)(T[e]>>(64*h));terminal[e]=_mm512_maskz_mov_epi8(mask,one);}
  // First enforce endpoint balance for every variable.
  for(int i=0;i<n;i++){int a=2*i,b=a+1;V x=_mm512_min_epu8(c[a],_mm512_add_epi8(c[b],terminal[a])),y=_mm512_min_epu8(c[b],_mm512_add_epi8(c[a],terminal[b]));c[a]=x;c[b]=y;}
  for(int i=0;i<K;i++){int p=order[i];V t=terminal[p];unsigned a=out[p];while(a){int e=__builtin_ctz(a);a&=a-1;t=_mm512_adds_epu8(t,c[e]);}
   c[p]=_mm512_min_epu8(c[p],t);c[p^1]=_mm512_min_epu8(c[p^1],_mm512_add_epi8(c[p],terminal[p^1]));
  }
  V q[7];for(int i=0;i<n;i++){int a=2*i,b=a+1;V ca=_mm512_min_epu8(c[a],_mm512_add_epi8(c[b],terminal[a])),cb=_mm512_min_epu8(c[b],_mm512_add_epi8(c[a],terminal[b]));q[i]=_mm512_add_epi8(ca,cb);}
  for(auto[S,cut]:cuts){V sum=_mm512_setzero_si512();while(S){int i=__builtin_ctz(S);S&=S-1;sum=_mm512_adds_epu8(sum,q[i]);}valid&=_mm512_cmpgt_epu8_mask(sum,_mm512_set1_epi8(cut));if(!valid)break;}
  result|=U(valid)<<(64*h);
 }
 return result;
}

U pairlower(U good,Node const&node,const uint8_t*const*cap,int e){
 int p=e^1,lo=__builtin_popcount(node.a[p]),lp=__builtin_popcount(node.a[e]);
 U result=0;
 const V a=_mm512_set1_epi8(lo),b=_mm512_set1_epi8(lp),one=_mm512_set1_epi8(1);
 for(int h=0;h<2;h++){
  uint64_t valid=(uint64_t)(good>>(64*h));if(!valid)continue;
  V x=_mm512_loadu_si512(cap[e]+64*h),y=_mm512_loadu_si512(cap[p]+64*h);
  uint64_t goal=(uint64_t)(T[e]>>(64*h));
  // If e final, c_e>=c_p and c_p>=c_e-1.
  // If p final, reverse. Use already proven row lower counts.
  x=_mm512_mask_add_epi8(x,~goal,x,one);y=_mm512_mask_add_epi8(y,goal,y,one);
  valid&=_mm512_cmpge_epu8_mask(x,a)&_mm512_cmpge_epu8_mask(y,b);
  result|=U(valid)<<(64*h);
 }return result;
}
long long refineSkip=0,refineQueries=0;
long long capSkip=0,capQueries=0,partialSkip=0;
long long all=0,dagSkip=0,funcSkip=0,freeSkip=0,checked=0,symSkip=0,goalSkip=0,envSkip=0,goalQueries=0;int best=0;
int main(int argc,char**argv){ifstream f(argv[1]);int nT;f>>n>>nT;N=1<<n;full=N==128?~U(0):bit(N)-1;
 for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 vector<Topo>V(nT);for(auto&t:V){int k,z;f>>t.count>>t.threshold>>k>>z>>t.W;while(z--){int s,c;f>>s>>c;t.cuts.emplace_back(s,c);}t.B.resize(k);for(auto&b:t.B){int d;f>>d;b.resize(d);for(int&x:b)f>>x;}}
 int begin=atoi(argv[2]),end=min(nT,atoi(argv[3]));auto t0=chrono::steady_clock::now();
 ifstream ef(string(argv[1])+".goal-envelope");int cnt;ef>>cnt;assert(cnt==nT);vector<vector<U>>envelope(nT);
 for(int t=0;t<nT;t++){int k;ef>>k;envelope[t].resize(k);for(int i=0;i<k;i++)for(int g=0;g<N;g++){int b;ef>>b;if(b>=V[t].threshold)envelope[t][i]|=bit(g);}}
 for(int ix=begin;ix<end;ix++){auto&t=V[ix];L=t.threshold;cuts=t.cuts;bridgeMask=t.W;vector<vector<Cfg>>A;unsigned long long count=1;int last=t.B.size()-1;
  for(int d=0;d<last;d++){auto c=configs(t.B[d]);count*=c.size();A.push_back(move(c));}
  assert(t.count%count==0);unsigned long long lastCount=t.count/count;A.push_back({});
  cout<<"PREFIX "<<last<<" small configs "<<count<<" unknown connected configs "<<lastCount<<endl;
  ofstream boxes(string("incidence-bridge-boxes-")+to_string(ix)+".body");long long nboxes=0;unsigned long long boxraw=0;
  auto autos=automorphisms(t);cout<<"AUT "<<ix<<" size "<<autos.size()+1<<endl;
  // Cfg groups share all data consumed by the terminal/row-cap filtering.
  // Actual graph rows remain distinct and are still individually checked
  // after the common filter. This amortizes SIMD and projection masks.
  vector<vector<vector<int>>>groups(A.size());
  for(int d=0;d<(int)A.size();d++){
   unordered_map<string,int>ids;
   for(int j=0;j<(int)A[d].size();j++){
    auto&x=A[d][j];string key;for(int i=0;i<(int)t.B[d].size();i++){int e=t.B[d][i];key.push_back((char)__builtin_popcount(x.a.a[e]));key.append((char const*)x.cap[i].data(),N);}
    key.append((char const*)&x.goalok,sizeof(x.goalok));key.append((char const*)x.mono.data(),sizeof(x.mono));key.push_back(x.uncond);
    auto[it,newkey]=ids.emplace(key,groups[d].size());if(newkey)groups[d].push_back({});groups[d][it->second].push_back(j);
   }
   cout<<"GROUP bin "<<d<<" rows "<<A[d].size()<<" signatures "<<groups[d].size()<<endl;
  }
  vector<unsigned>assigned(A.size()+1);vector<unsigned long long>remain(A.size()+1,1);
  for(int d=0;d<(int)A.size();d++){assigned[d+1]=assigned[d];for(int e:t.B[d])assigned[d+1]|=1u<<e;}
  remain[last]=lastCount;for(int d=last-1;d>=0;d--)remain[d]=remain[d+1]*A[d].size();
  vector<vector<pair<int,int>>>stage(A.size()+1);
  for(int d=0;d<=(int)A.size();d++){int know=bridgeMask,changed=0;
   for(int i=0;i<n;i++)if((assigned[d]>>(2*i))&3)know|=1<<i;
   if(!d)changed=bridgeMask;else for(int e:t.B[d-1])changed|=1<<(e/2);
   for(auto[S,c]:cuts)if((S&know)==S&&(S&changed))stage[d].emplace_back(S,c);
  }
  array<uint8_t,128>open{},bridge{};open.fill(51);bridge.fill(1);
  long long o=all,d0=dagSkip,f0=funcSkip,u0=freeSkip,c0=checked,y0=symSkip,z0=goalSkip,w0=envSkip,q0=goalQueries,p0=partialSkip,v0=capSkip,b0=capQueries,r0=refineSkip,rq0=refineQueries;Node node;Mask M{};const uint8_t*cap[14]{};
  auto rec=[&](auto&&self,int d,bool cyc,bool multi,unsigned uncond,U valid,array<U,4>mono)->bool{
   if(!valid){all+=remain[d];goalSkip+=remain[d];return false;}
   if(noncanon(node,autos,assigned[d])){all+=remain[d];symSkip+=remain[d];return false;}
   if(d==last){
    all+=lastCount;U goals=valid&envelope[ix][uncond|(1u<<last)];if(!goals){envSkip+=lastCount;return false;}
    vector<unsigned>stabilizer;
    for(int z=0;z<(int)autos.size();z++){
     bool same=true;auto&g=autos[z];for(int e=0;e<14;e++)if(assigned[d]>>e&1){int j=g.inv[e];if(!(assigned[d]>>j&1)||node.a[e]!=g.m[node.a[j]]){same=false;break;}}
     if(same)stabilizer.push_back(z);
    }
    while(goals){int g=first(goals);goals&=goals-1;unsigned term=0;for(int i=0;i<n;i++)term|=1<<(2*i+(g>>i&1));
     bool canonical=true;for(int z:stabilizer){unsigned tt=autos[z].m[term];int gg=0;for(int i=0;i<n;i++)if(tt>>(2*i+1)&1)gg|=1<<i;if(gg<g){canonical=false;break;}}
     if(!canonical)continue;
     int C[14],lo[14]{};for(int e=0;e<14;e++){C[e]=(assigned[d]>>e&1)?cap[e][g]:((bridgeMask>>(e/2)&1)?1:51);if(assigned[d]>>e&1)lo[e]=__builtin_popcount(node.a[e]);}
     if(any_of(t.B[last].begin(),t.B[last].end(),[&](int e){return !C[e]&&(term>>e&1);}))continue;
     vector<vector<unsigned>>O;unsigned long long raw=1;
     for(int e:t.B[last]){
      int maxm=min(C[e],C[e^1]+int(term>>e&1));int minm=((term>>e&1)||lo[e^1]>int(term>>(e^1)&1));
      vector<unsigned>q;for(unsigned m=0;m<(1u<<t.B[last].size());m++){unsigned a=0;bool ok=true;for(int j=0;j<(int)t.B[last].size();j++)if(m>>j&1){int p=t.B[last][j];if(p/2==e/2||(a>>(p^1)&1)){ok=false;break;}a|=1<<p;}
       if(ok&&__builtin_popcount(a)>=minm&&__builtin_popcount(a)<=maxm)q.push_back(a);}
      if(maxm>=1)q.push_back(1u<<(e^1));raw*=q.size();O.push_back(move(q));
     }
     if(!raw)continue;
     U starts=0;for(int s=0;s<128;s++){if(!(__builtin_popcount(s^g)&1))continue;bool ok=true;for(int i=0;i<n;i++){int e=2*i+(1-(g>>i&1));if(!C[e]&&((s^g)>>i&1)==0){ok=false;break;}}if(ok)starts|=bit(s);}if(!starts)continue;
     nboxes++;boxraw+=raw;
     boxes<<raw<<" "<<g<<" "<<(uint64_t)starts<<" "<<(uint64_t)(starts>>64)<<" "<<t.B[last].size()<<"\n";
     for(int e=0;e<14;e++)boxes<<((assigned[d]>>e&1)?node.a[e]:0)<<" ";boxes<<"\n";
     for(int i=0;i<(int)t.B[last].size();i++){boxes<<t.B[last][i]<<" "<<O[i].size();for(auto q:O[i])boxes<<" "<<q;boxes<<"\n";}
    }
    checked+=lastCount;return false;
   }
   for(auto const&G:groups[d]){
    auto&x=A[d][G[0]];
    for(int i=0;i<(int)t.B[d].size();i++){int e=t.B[d][i];node.a[e]=x.a.a[e];cap[e]=x.cap[i].data();}
    array<U,4>next;for(int k=0;k<4;k++){next[k]=mono[k]|x.mono[k];for(int j=0;j<k;j++)next[k]|=mono[j]&x.mono[k-1-j];}
    U good=valid&x.goalok;
    for(int e:t.B[d])if((assigned[d+1]>>(e^1)&1)&&((assigned[d]>>(e^1)&1)||e%2==0)){
     good=pairlower(good,node,cap,e);if(!good)break;
    }
    if(!good){all+=remain[d+1]*G.size();goalSkip+=remain[d+1]*G.size();continue;}
    if(!stage[d+1].empty()){
     const uint8_t*p[14];for(int e=0;e<2*n;e++)p[e]=(assigned[d+1]>>e&1)?cap[e]:((bridgeMask>>(e/2)&1)?bridge.data():open.data());
     good=stagebound(good,p,stage[d+1]);if(!good){all+=remain[d+1]*G.size();partialSkip+=remain[d+1]*G.size();continue;}
    }
    for(int j:G){auto&y=A[d][j];for(int i=0;i<(int)t.B[d].size();i++){int e=t.B[d][i];node.a[e]=y.a.a[e];M[e]=y.m[e];cap[e]=y.cap[i].data();}
     if(self(self,d+1,cyc||y.cycle,multi||y.multi,uncond|(unsigned(y.uncond)<<d),good,next))return true;
    }
   }
   return false;
  };
  const uint8_t*pc[14];for(int e=0;e<2*n;e++)pc[e]=((bridgeMask>>(e/2)&1)?bridge.data():open.data());
  U init=stagebound(full,pc,stage[0]);if(rec(rec,0,false,false,0,init,{}))return 0;assert((unsigned long long)(all-o)==t.count);boxes.close();cout<<"BOXES "<<nboxes<<" raw "<<boxraw<<endl;cout<<"PART "<<ix<<" count "<<t.count<<" dag "<<dagSkip-d0<<" functional "<<funcSkip-f0<<" freebit "<<freeSkip-u0<<" partial "<<partialSkip-p0<<" goalcut "<<goalSkip-z0<<" envcut "<<envSkip-w0<<" refined "<<refineSkip-r0<<" refinedqueries "<<refineQueries-rq0<<" capcut "<<capSkip-v0<<" capqueries "<<capQueries-b0<<" goalqueries "<<goalQueries-q0<<" symmetry "<<symSkip-y0<<" checked "<<checked-c0<<" observed "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"DONE "<<begin<<" "<<end<<" graphs "<<all<<" dag "<<dagSkip<<" functional "<<funcSkip<<" freebit "<<freeSkip<<" partial "<<partialSkip<<" goalcut "<<goalSkip<<" envcut "<<envSkip<<" refined "<<refineSkip<<" refinedqueries "<<refineQueries<<" capcut "<<capSkip<<" capqueries "<<capQueries<<" goalqueries "<<goalQueries<<" symmetry "<<symSkip<<" checked "<<checked<<" centers "<<actualCenters<<" skips "<<centerExcluded<<" observed "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
