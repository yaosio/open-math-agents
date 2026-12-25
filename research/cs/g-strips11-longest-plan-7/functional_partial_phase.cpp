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
long long matchn=0,coarsecut=0,finecut=0,checked=0,certcalls=0,symbolicfirst=0,unanchored=0,windowcuts=0,phasecuts=0;int best=0;
int main(int argc,char**argv){ifstream f(argv[1]);int litn,nt;f>>litn>>nt;n=litn/2;assert(n==7);N=128;full=~U(0);L=51;
 for(int p=0;p<14;p++)for(int u=0;u<128;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 vector<Topo>A(nt);for(auto&t:A){int m,k;f>>m>>k;t.edges.resize(m);t.cycles.resize(k);for(auto&[p,e]:t.edges)f>>p>>e;for(auto&c:t.cycles){int k;f>>k;c.resize(k);for(int&v:c)f>>v;}for(int&x:t.leaf)f>>x;}
 int begin=argc>2?atoi(argv[2]):0,end=argc>3?atoi(argv[3]):nt,mode=argc>4?atoi(argv[4]):1;auto t0=chrono::steady_clock::now();
 for(int ix=begin;ix<min(nt,end);ix++){auto&t=A[ix];if(accumulate(t.cycles.begin(),t.cycles.end(),0,[](int s,auto const&c){return s+(int)c.size();})==14){cout<<"SKIP "<<ix<<" known balanced permutation class"<<endl;continue;}array<int,14>var{},sgn{},mate{},cycid,next,sub{};cycid.fill(-1);next.fill(-1);int k=t.cycles.size();array<bool,14>root;root.fill(true);array<int,14>parent;parent.fill(-1);for(auto[p,e]:t.edges){root[e]=false;parent[e]=p;}for(int i=0;i<k;i++){auto&c=t.cycles[i];for(int j=0;j<(int)c.size();j++){cycid[c[j]]=i;next[c[j]]=c[(j+1)%c.size()];}}
  // Each attachment tree has its own descendants, excluding other cycle nodes.
  array<vector<int>,14>children;for(auto[p,e]:t.edges)if(cycid[e]<0)children[p].push_back(e);
  auto dfs=[&](auto&&self,int u)->int{int m=1<<u;for(int v:children[u])m|=self(self,v);return sub[u]=m;};
  for(auto&c:t.cycles)for(int u:c)dfs(dfs,u);for(int i=0;i<14;i++)if(root[i]){dfs(dfs,i);sub[i]=0;}
  long long o=matchn,oc=coarsecut,of=finecut,oe=checked;int local=0;
  auto process=[&](){
   matchn++;
   // All seven variables must change in any candidate 51-prefix.
   // Root literals are initially true and can never be reactivated.
   // Within a phase, their fixed values may disable further moves.
   // Bound each phase by its actual available one-/two-way variables;
   // then longest path DP over the monotone root phase DAG.
   int rv[7],ri[7],rn=0;fill(ri,ri+7,-1);
   for(int p=0;p<14;p++)if(root[p]){ri[var[p]]=rn;rv[rn++]=p;}
   constexpr int MM[8]={0,1,3,7,15,29,39,127};
   int dp[8];fill(dp,dp+8,-1000);dp[0]=0;for(int phase=0;phase<(1<<rn);phase++){if(dp[phase]<0)continue;
    int both=0,once=0;
    for(int p=0;p<14;p++)if(p<mate[p]&&ri[var[p]]<0){
     int u[2]={p,mate[p]},count=0;
     for(int e:u){int g=parent[e];if(g<0)continue;int j=ri[var[g]];
      if(j>=0&&((g==rv[j])==(bool)(phase>>j&1)))continue;
      count++;
     }
     both+=count==2;once+=count==1;
    }
    int cap=min(MM[both+once],(once+1)*MM[both]+once);
    dp[phase]+=cap;
    for(int j=0;j<rn;j++)if(!(phase>>j&1)){
     int g=parent[mate[rv[j]]];if(g<0)continue;int i=ri[var[g]];
     if(i>=0&&((g==rv[i])==(bool)(phase>>i&1)))continue;
     int q=phase|1<<j;dp[q]=max(dp[q],dp[phase]+1);
    }
   }
   if(dp[(1<<rn)-1]<51){coarsecut++;phasecuts++;return false;}

   int b0[14],w[14];
   for(int i=0;i<14;i++){int mask=0,m=sub[i];while(m){int p=__builtin_ctz(m);m&=m-1;mask|=1<<var[p];}w[i]=__builtin_popcount((unsigned)mask);b0[i]=cycid[i]<0?w[i]:100;}
   bool infinite=false;auto calc=[&](int term)->int{
    int b[14],weight[14];if(term<0){copy(b0,b0+14,b);copy(w,w+14,weight);}else for(int i=0;i<14;i++){weight[i]=__builtin_popcount((unsigned)(sub[i]&term));b[i]=cycid[i]<0?weight[i]:100;}
    for(int z=0;z<14;z++){bool change=false;for(int i=0;i<14;i++){int d=b[mate[i]]+(term<0||((term>>i)&1));if(d<b[i]){b[i]=d;change=true;}if(next[i]>=0){d=b[next[i]]+weight[i];if(d<b[i]){b[i]=d;change=true;}}}if(!change)break;}
    if(term>=0)for(int i=0;i<14;i++)if((term>>i&1)&&!b[i])return 0;
    if(term<0)infinite=*max_element(b,b+14)>=100;int sum=accumulate(b,b+14,0);
    if(term<0&&sum>=51){int v[7],j=0;for(int i=0;i<14;i++)if(i<mate[i])v[j++]=b[i]+b[mate[i]];sort(v,v+7);constexpr int M[8]={0,1,3,7,15,29,39,127};int B=0;for(int k=1;k<=7;k++){B+=v[k-1];if((B+1)*M[7-k]+B<51){windowcuts++;return 50;}}}
    return sum;
   };
   if(calc(-1)<51){coarsecut++;return false;}
   if(infinite){unanchored++;}else if(mode==4||mode==5||mode==6){
    // For each literal choose an explicit difference-constraint path to
    // a tree cap, then sum the affine bounds. One certificate can refute
    // many terminal choices simultaneously; iterate only worst survivor.
    array<int,128> up;up.fill(1400);for(int z=0;z<128;z++)for(int i=0;i<14;i++)if(root[i]&&sgn[i]==(z>>var[i]&1))up[z]=0;
    auto cert=[&](int term){
     certcalls++;int b[14],weight[14],coef[14][14]{},constant[14]{};
     for(int i=0;i<14;i++){weight[i]=term<0?w[i]:__builtin_popcount((unsigned)(sub[i]&term));b[i]=cycid[i]<0?weight[i]:100;
      if(cycid[i]<0){int q=sub[i];while(q){int v=__builtin_ctz(q);q&=q-1;coef[i][v]=1;}}else constant[i]=100;}
     auto relax=[&](int i,int j,int weight,int mask){if(b[j]+weight>=b[i])return false;b[i]=b[j]+weight;copy(coef[j],coef[j]+14,coef[i]);constant[i]=constant[j];while(mask){int q=__builtin_ctz(mask);mask&=mask-1;coef[i][q]++;}return true;};
     for(int z=0;z<14;z++){bool change=false;for(int i=0;i<14;i++){change|=relax(i,mate[i],term<0||((term>>i)&1),1<<i);if(next[i]>=0)change|=relax(i,next[i],weight[i],sub[i]);}if(!change)break;}
     int a[14]{},c=0;for(int i=0;i<14;i++){c+=constant[i];for(int j=0;j<14;j++)a[j]+=coef[i][j];}
     // Evaluate the total affine upper bound for all 128 sign choices
     // with Gray-code increments, not 128 independent relaxations.
     int diff[7]{},val=c;for(int i=0;i<14;i++){if(sgn[i]==0){val+=a[i];diff[var[i]]-=a[i];}else diff[var[i]]+=a[i];}
     int z=0;up[0]=min(up[0],val);for(int k=1;k<128;k++){int q=k^(k>>1),j=__builtin_ctz((unsigned)(z^q));val+=(q>>j&1)?diff[j]:-diff[j];z=q;up[q]=min(up[q],val);}
     return accumulate(b,b+14,0);
    };
    cert(-1);int v=*max_element(up.begin(),up.end());if(v<51){finecut++;symbolicfirst++;return false;}
    if(mode==5){return false;} // first affine pass only, diagnostics
    for(int it=0;it<128;it++){
     auto q=max_element(up.begin(),up.end());if(*q<51){finecut++;return false;}
     int t=q-up.begin(),term=0;for(int i=0;i<14;i++)if(sgn[i]==(t>>var[i]&1))term|=1<<i;
     if(cert(term)>=51)break;
    }
   }else if(mode>=2){bool possible=false;for(int z=0;z<128;z++){int term=0;for(int i=0;i<14;i++)if(sgn[i]==(z>>var[i]&1))term|=1<<i;if(calc(term)>=51){possible=true;break;}}if(!possible){finecut++;return false;}}
   if(mode!=3&&mode!=6)return false;
   Mask g{};Node A;for(auto[p,e]:t.edges){int x=2*var[p]+sgn[p],y=2*var[e]+sgn[e];A.a[y]|=1<<x;g[y]|=T[x]&OLD[y];}
   int s=-1,d=centersearch(g,L,s);checked+=N;local=max(local,d);if(d>best){best=d;cout<<"BEST "<<best<<" topology "<<ix<<" matching "<<matchn<<endl;}if(d>=L){int D[128],v=distances(g,s,D),goal=0;while(D[goal]!=v)goal++;Node conv;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(A.a[e]>>p&1)add(conv,p^(s>>(p/2)&1),e^(s>>(e/2)&1));output(conv,goal^s,v);return true;}return false;
  };
  auto rec=[&](auto&&self,int used,int j)->bool{
   if(j==7)return process();int a=0;while(used>>a&1)a++;int twin=0;
   for(int b=a+1;b<14;b++)if(!(used>>b&1)){if(root[a]&&root[b])continue;if(t.leaf[b]>=0){int p=t.leaf[b];if(twin>>p&1)continue;twin|=1<<p;}mate[a]=b;mate[b]=a;var[a]=var[b]=j;sgn[a]=0;sgn[b]=1;if(self(self,used|(1<<a)|(1<<b),j+1))return true;}return false;
  };
  if(rec(rec,0,0))return 0;
  cout<<"PART "<<ix<<" matches "<<matchn-o<<" coarse "<<coarsecut-oc<<" fine "<<finecut-of<<" evaluated "<<checked-oe<<" observed "<<local<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"DONE matches "<<matchn<<" coarse "<<coarsecut<<" fine "<<finecut<<" evaluated "<<checked<<" unanchored "<<unanchored<<" certcalls "<<certcalls<<" symbolicfirst "<<symbolicfirst<<" phasecuts "<<phasecuts<<" windowcuts "<<windowcuts<<" observed "<<best<<" centers "<<actualCenters<<" skips "<<centerExcluded<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
