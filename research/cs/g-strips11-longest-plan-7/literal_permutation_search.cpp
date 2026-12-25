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

using P=array<int,14>;
long long rawmatch=0,canonmatch=0,connectedmatch=0,orientation=0,cold=0,checked=0;int best=0;bool found=false;
vector<vector<int>>parts;
void partitions(int r,int min,vector<int>p){if(!r){parts.push_back(p);return;}for(int k=min;k<=r;k++){p.push_back(k);partitions(r-k,k,p);p.pop_back();}}
int main(int argc,char**argv){
 n=argc>1?atoi(argv[1]):7;L=argc>2?atoi(argv[2]):51;bool prune=argc>3?atoi(argv[3]):1,canonical=argc>4?atoi(argv[4]):1;int pbegin=argc>5?atoi(argv[5]):0,pend=argc>6?atoi(argv[6]):999;
 N=1<<n;full=N==128?~U(0):(bit(N)-1);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 partitions(2*n,2,{});pend=min(pend,(int)parts.size());
 auto start=chrono::steady_clock::now();
 for(int pi=pbegin;pi<pend;pi++){auto &C=parts[pi];P next{},cycle{},mate{},var{},sgn{};mate.fill(-1);vector<int>offs;int at=0;
  vector<P>gens;P id{};iota(id.begin(),id.end(),0);
  for(int cy=0;cy<(int)C.size();cy++){int q=C[cy];offs.push_back(at);for(int j=0;j<q;j++){next[at+j]=at+(j+1)%q;cycle[at+j]=cy;}for(int rot=1;rot<q;rot++){P g=id;for(int j=0;j<q;j++)g[at+j]=at+(j+rot)%q;gens.push_back(g);}at+=q;}
  for(int i=0;i+1<(int)C.size();i++)if(C[i]==C[i+1]){P g=id;for(int j=0;j<C[i];j++)swap(g[offs[i]+j],g[offs[i+1]+j]);gens.push_back(g);}
  long long rm0=rawmatch,cm0=canonmatch,co0=connectedmatch,ch0=checked,cl0=cold,or0=orientation;int local=0;
  auto iscanon=[&](){if(!canonical)return true;for(const P&g:gens){P q;for(int i=0;i<2*n;i++)q[g[i]]=g[mate[i]];for(int i=0;i<2*n;i++){if(q[i]<mate[i])return false;if(q[i]>mate[i])break;}}return true;};
  auto connected=[&](){int seen=1,old=0;while(seen!=old){old=seen;for(int i=0;i<2*n;i++){int a=var[i],b=var[next[i]];if((seen>>a&1)||(seen>>b&1))seen|=(1<<a)|(1<<b);}}return seen==N-1;};
  auto process=[&](){
   rawmatch++; if(!iscanon())return false;canonmatch++;if(prune&&!connected())return false;connectedmatch++;
   array<Mask,8> batch{};array<Node,8> bn{};int nb=0,D[128];
   auto flush=[&](){if(!nb)return false;int count=nb;for(int j=nb;j<8;j++)batch[j]={};int d=n==7?batch_ecc(batch):0;if(n!=7)for(int j=0;j<count;j++)d=max(d,eccentricity(batch[j]));local=max(local,d);if(d>best){best=d;cout<<"BEST "<<best<<" partition "<<pi<<" checked "<<checked<<endl;}
    if(d>=L){for(int j=0;j<count;j++){int v=distances(batch[j],0,D);if(v>=L){int g=0;while(D[g]!=v)g++;output(bn[j],g,v);return true;}}}
    nb=0;return false;};
   for(int a=0;a<N;a++){orientation++;int init=0;P lit{};for(int i=0;i<2*n;i++){int s=sgn[i]^(a>>var[i]&1);lit[i]=2*var[i]+s;if(s==0)init|=1<<cycle[i];}
    if(prune&&init!=(1<<(int)C.size())-1){cold++;continue;}
    Node s;Mask m{};for(int i=0;i<2*n;i++){int p=lit[i],e=lit[next[i]];s.a[e]=1<<p;m[e]=T[p]&OLD[e];}
    batch[nb]=m;bn[nb]=s;checked++;if(++nb==8&&flush())return true;
   }return flush();
  };
  auto rec=[&](auto&&self,int used,int k)->bool{
   if(k==n)return process();
   int a=0;while(used>>a&1)a++;
   for(int b=a+1;b<2*n;b++)if(!(used>>b&1)){mate[a]=b;mate[b]=a;var[a]=var[b]=k;sgn[a]=0;sgn[b]=1;
    if(self(self,used|(1<<a)|(1<<b),k+1))return true;}
   return false;
  };
  if(rec(rec,0,0))return 0;
  cout<<"PART "<<pi<<" cycle lengths";for(int z:C)cout<<" "<<z;
  cout<<" rawmatch "<<rawmatch-rm0<<" canonicalmatch "<<canonmatch-cm0<<" connectedmatch "<<connectedmatch-co0<<" orientations "<<orientation-or0<<" cold "<<cold-cl0<<" evaluated "<<checked-ch0<<" best "<<local<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"DONE partitions "<<pbegin<<" "<<pend<<" rawmatch "<<rawmatch<<" canonicalmatch "<<canonmatch<<" connectedmatch "<<connectedmatch<<" orientations "<<orientation<<" cold "<<cold<<" evaluated "<<checked<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
