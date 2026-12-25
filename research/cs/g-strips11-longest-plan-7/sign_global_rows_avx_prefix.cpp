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
int batch_ecc_vectors(V ml[14],V mh[14]){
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

int batch_ecc(const array<Mask,8>&g){
 V ml[14],mh[14];
 for(int e=0;e<14;e++){
  ml[e]=_mm512_set_epi64((uint64_t)g[7][e],(uint64_t)g[6][e],(uint64_t)g[5][e],(uint64_t)g[4][e],(uint64_t)g[3][e],(uint64_t)g[2][e],(uint64_t)g[1][e],(uint64_t)g[0][e]);
  mh[e]=_mm512_set_epi64((uint64_t)(g[7][e]>>64),(uint64_t)(g[6][e]>>64),(uint64_t)(g[5][e]>>64),(uint64_t)(g[4][e]>>64),(uint64_t)(g[3][e]>>64),(uint64_t)(g[2][e]>>64),(uint64_t)(g[1][e]>>64),(uint64_t)(g[0][e]>>64));
 }
 return batch_ecc_vectors(ml,mh);
}

struct Row{U m0,m1;uint16_t a0,a1;};
int batch_prefix(const Mask&g,int idx,const array<Row,8>&r,int count){
 V ml[14],mh[14];
 for(int e=0;e<14;e++){ml[e]=_mm512_set1_epi64((uint64_t)g[e]);mh[e]=_mm512_set1_epi64((uint64_t)(g[e]>>64));}
 alignas(64) uint64_t l0[8],h0[8],l1[8],h1[8];
 for(int i=0;i<8;i++){auto q=r[i<count?i:0];l0[i]=(uint64_t)q.m0;h0[i]=(uint64_t)(q.m0>>64);l1[i]=(uint64_t)q.m1;h1[i]=(uint64_t)(q.m1>>64);}
 ml[2*idx]=_mm512_load_si512(l0);mh[2*idx]=_mm512_load_si512(h0);ml[2*idx+1]=_mm512_load_si512(l1);mh[2*idx+1]=_mm512_load_si512(h1);
 return batch_ecc_vectors(ml,mh);
}

struct Layer{int idx;vector<Row> rows;vector<vector<int>> nxt;vector<long long> count;};
int main(int argc,char**argv){
 ifstream f(argv[1]);long long total;f>>n>>total;N=1<<n;L=argc>4?atoi(argv[4]):51;full=N==128?~U(0):(bit(N)-1);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 vector<Layer>A(n+1);
 for(int l=0;l<n;l++){int rs,ss;f>>A[l].idx>>rs>>ss;A[l].rows.resize(rs);A[l].nxt.assign(ss,vector<int>(rs));A[l].count.resize(ss);
 for(auto&r:A[l].rows){uint64_t a,b,c,d;f>>a>>b>>c>>d>>r.a0>>r.a1;r.m0=U(a)|(U(b)<<64);r.m1=U(c)|(U(d)<<64);}
 for(auto&v:A[l].nxt)for(auto&k:v)f>>k; for(auto&c:A[l].count)f>>c;}
 A[n].count={1}; // all surviving terminal states have full balanced coverage
 long long lo=argc>2?atoll(argv[2]):0,hi=argc>3?min(atoll(argv[3]),total):total,checked=0;int best=0,D[128];Mask graph{};Node node;
 auto start=chrono::steady_clock::now();
 array<Mask,8> batch{};array<Node,8> bn{};int nb=0;
 auto flush=[&](){if(!nb)return false;int count=nb;for(int i=nb;i<8;i++)batch[i]={};int d=batch_ecc(batch);nb=0;if(d>best){best=d;cout<<"BEST "<<best<<" checked "<<checked<<endl;}
  if(d>=L)for(int i=0;i<count;i++){int q=distances(batch[i],0,D);if(q>=L){int g=0;while(D[g]!=q)g++;output(bn[i],g,q);return true;}}
  return false;};
 auto rec=[&](auto&&self,int j,int s,long long a,long long b)->bool{
  if(a>=b)return false;
  if(j==n){checked++;if(n==7){batch[nb]=graph;bn[nb]=node;if(++nb==8)return flush();return false;}int d=eccentricity(graph);if(d>best){best=d;cout<<"BEST "<<best<<" checked "<<checked<<endl;}if(d>=L){assert(distances(graph,0,D)==d);int g=0;while(D[g]!=d)g++;output(node,g,d);return true;}return false;}
  auto&z=A[j];int idx=z.idx;long long pos=0;
  if(n==7&&j==n-1){array<Row,8> r;int k0=0;
   auto run=[&](){if(!k0)return false;checked+=k0;int d=batch_prefix(graph,idx,r,k0);
    if(d>best){best=d;cout<<"BEST "<<best<<" checked "<<checked<<endl;}
    if(d>=L){for(int t=0;t<k0;t++){auto q=r[t];graph[2*idx]=q.m0;graph[2*idx+1]=q.m1;node.a[2*idx]=q.a0;node.a[2*idx+1]=q.a1;int e=distances(graph,0,D);if(e>=L){int g=0;while(D[g]!=e)g++;output(node,g,e);return true;}}}k0=0;return false;};
   for(int i=0;i<(int)z.rows.size();i++){if(z.nxt[s][i]<0)continue;if(pos>=a&&pos<b){r[k0++]=z.rows[i];if(k0==8&&run())return true;}if(++pos>=b)break;}return run();}

  for(int i=0;i<(int)z.rows.size();i++){int k=z.nxt[s][i];if(k<0)continue;long long c=A[j+1].count[k];if(pos+c<=a){pos+=c;continue;}if(pos>=b)break;auto r=z.rows[i];graph[2*idx]=r.m0;graph[2*idx+1]=r.m1;node.a[2*idx]=r.a0;node.a[2*idx+1]=r.a1;
   if(self(self,j+1,k,max(0LL,a-pos),min(c,b-pos)))return true;pos+=c;}
  return false;
 };
 if(rec(rec,0,0,lo,hi)||flush())return 0;cout<<"DONE unique graphs "<<checked<<" range "<<lo<<" "<<hi<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;assert(checked==hi-lo);
}
