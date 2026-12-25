// Exact edge-based deletion search over unary OR guards.
// A required edge is a monotone OR clause in the guards of its effect.
// Disabling an optional edge removes ALL its enabled guards simultaneously.
// Branch on the first disabled edge of a short path, require predecessor
// edges in the branch order. Guaranteed edges are those whose enabled-guard
// mask contains a required clause; this is exact implication for a monotone
// OR-clause family on one effect. No graph-subset enumeration.
#define main collect_main
#include "prefix_collect.cpp"
#undef main
struct S{uint16_t a[14]={},cl[14][64]={};uint8_t k[14]={};};
U UNI[16384],INT[16384];uint16_t truth[128];int goal;
long long nodes=0,unreachable=0,guaranteedcut=0,forced=0,invalid=0;int best=0;long long windowcut=0,layercut=0,matchcut=0,propdeleted=0,propcut=0,waydeleted=0,wayclauses=0,waycut=0,mindeleted=0,mincut=0,subcut=0,subclauses=0,twocuts=0,requirecuts=0;long long limit=0;bool stopped=false,allused=false;volatile sig_atomic_t interrupted=0;vector<S> pending;int minreset=0;
Mask avail(S const&s){Mask m{};for(int e=0;e<2*n;e++)m[e]=UNI[s.a[e]]&OLD[e];return m;}
Mask guaranteed(S const&s){Mask m{};for(int e=0;e<2*n;e++){for(int j=0;j<s.k[e];j++)m[e]|=INT[s.cl[e][j]];m[e]&=OLD[e];}return m;}
int gd(Mask const&m){U fr=1,seen=1;int d=0;while(fr){if(fr&bit(goal))return d;fr=step(fr,m)&~seen;seen|=fr;d++;}return 255;}
bool addcl(S&s,int e,uint16_t mask){mask&=s.a[e];if(!mask)return false;for(int j=0;j<s.k[e];j++)if((s.cl[e][j]&mask)==s.cl[e][j])return true;int k=0;for(int j=0;j<s.k[e];j++)if((s.cl[e][j]&mask)!=mask)s.cl[e][k++]=s.cl[e][j];if(k>=64)abort();s.cl[e][k]=mask;s.k[e]=k+1;return true;}
bool del(S&s,int e,uint16_t mask){s.a[e]&=~mask;uint16_t old[64];int k=s.k[e];copy(s.cl[e],s.cl[e]+k,old);s.k[e]=0;for(int j=0;j<k;j++)if(!addcl(s,e,old[j]))return false;return true;}
Node node(S const&s){Node b;copy(s.a,s.a+2*n,b.a.begin());return b;}
struct Move{int e;uint16_t g;int score;};
vector<Move> support(S const&s,Mask const&a,Mask const&m,int const*D){
 int c[128],par[128],pe[128];fill(c,c+N,1000);c[0]=0;
 U layer[129]={};for(int v=0;v<N;v++)if(D[v]<=D[goal])layer[D[v]]|=bit(v);
 for(int h=1;h<=D[goal];h++){U q=layer[h];while(q){int v=first(q);q&=q-1;
  for(int i=0;i<n;i++){int u=v^(1<<i),e=2*i+(v>>i&1);if(D[u]!=h-1||!(a[e]&bit(u)))continue;int cost=c[u]+(!(m[e]&bit(u)));if(cost<c[v]){c[v]=cost;par[v]=u;pe[v]=e;}}
 }}
 vector<Move>z;int v=goal;while(v){int u=par[v],e=pe[v];if(!(m[e]&bit(u))){uint16_t g=s.a[e]&truth[u];bool duplicate=false;for(auto&q:z)duplicate|=q.e==e&&q.g==g;if(!duplicate)z.push_back({e,g,0});}v=u;}
 return z;
}

uint16_t swapmask(uint16_t x,int i,int j){unsigned a=(x>>(2*i))&3,b=(x>>(2*j))&3;return x^((a^b)<<(2*i))^((a^b)<<(2*j));}
int swape(int e,int i,int j){return e/2==i?2*j+e%2:e/2==j?2*i+e%2:e;}
vector<pair<int,int>> autos(S const&s){
 vector<pair<int,int>>z;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((goal>>i&1)==(goal>>j&1)){
  bool ok=true;for(int e=0;e<2*n;e++){int q=swape(e,i,j);if(s.k[e]!=s.k[q]||swapmask(s.a[e],i,j)!=s.a[q]){ok=false;break;}}
  if(!ok)continue;
  for(int e=0;e<2*n&&ok;e++){int q=swape(e,i,j);for(int k=0;k<s.k[e]&&ok;k++){uint16_t c=swapmask(s.cl[e][k],i,j);bool hit=false;for(int l=0;l<s.k[q];l++)hit|=s.cl[q][l]==c;if(!hit)ok=false;}}
  if(ok)z.push_back({i,j});
 }
 return z;
}
bool require_orbit(S&s,int e,uint16_t g,vector<pair<int,int>>const&H){
 if(H.empty())return addcl(s,e,g);
 vector<pair<int,uint16_t>>q={{e,g}};unordered_set<int>seen;seen.insert((e<<14)|g);
 for(int k=0;k<(int)q.size();k++){auto [a,b]=q[k];if(!addcl(s,a,b))return false;for(auto [i,j]:H){int ee=swape(a,i,j);uint16_t gg=swapmask(b,i,j);if(seen.insert((ee<<14)|gg).second)q.push_back({ee,gg});}}
 return true;
}

// Available graph gives lower distances; guaranteed graph gives upper
// distances in every satisfying subgraph. For a length-L geodesic, each
// vertex has a legal time interval [max(F,L-J),min(H,L-R)].
bool windowok(Mask const&a,Mask const&m,int const*F,U*domains){
 int R[128],H[128],J[128];distances(a,goal,R,true);
 // Cheap parity capacity of available start->goal corridor.
 int same=0,opp=0;
 for(int u=0;u<N;u++)if(F[u]!=255&&R[u]!=255){if(__builtin_popcount(u)%2)opp++;else same++;}
 if(min(2*same-1,2*opp)<L)return false;
 distances(m,0,H);distances(m,goal,J,true);
 U add_at[130]={},remove_at[130]={};int lo[128],hi[128];U parity[2]={EVEN,full&~EVEN};
 for(int u=0;u<N;u++){
  lo[u]=max(F[u],L-J[u]);hi[u]=min(H[u],L-R[u]);
  if(u==0)lo[u]=hi[u]=0;else if(u==goal)lo[u]=hi[u]=L;
  else{lo[u]=max(1,lo[u]);hi[u]=min(L-1,hi[u]);}
  if(lo[u]<=hi[u]&&hi[u]>=0&&lo[u]<=L){add_at[lo[u]]|=bit(u);remove_at[hi[u]+1]|=bit(u);}
 }
 // Assign distinct vertices to all positions using interval matching.
 // Earliest-deadline eligible choice for each parity is optimal.
 U active=0;U layers[129]={},allowed_at[129]={};
 // A small bucket queue by deadline implements earliest-deadline
 // matching in O(vertices+times) bit operations. Maintain independent
 // deadlines for each parity; expired buckets are masked out.
 U bucket[2][129]={},deadlines[2]={};
 for(int j=0;j<=L;j++){
  U arriving=add_at[j];while(arriving){int u=first(arriving);arriving&=arriving-1;int p=__builtin_popcount((unsigned)u)&1,h=hi[u];bucket[p][h]|=bit(u);deadlines[p]|=bit(h);}
  active|=add_at[j];active&=~remove_at[j];allowed_at[j]=active&parity[j%2];
  U q=deadlines[j%2]&(~U(0)<<j);if(!q)return false;
  int h=first(q),u=first(bucket[j%2][h]);bucket[j%2][h]&=~bit(u);
  if(!bucket[j%2][h])deadlines[j%2]&=~bit(h);
 }
 // Repeatedly enforce exact-layer walks and generalized arc consistency
 // of the all-different constraint via support in some full matching.
 // Every actual path survives both relaxations. Alternating right graph:
 // assigned right r -> each other candidate v of r's assigned layer.
 // Edge r->v belongs to some full matching iff v can reach an unmatched
 // right vertex, or v can reach r (an alternating cycle).
 while(true){
  layers[0]=1;for(int j=1;j<=L;j++){layers[j]=step(layers[j-1],a)&allowed_at[j];if(!layers[j]){layercut++;return false;}}
  U back[129]={};back[L]=bit(goal);for(int j=L-1;j>=1;j--)back[j]=step(back[j+1],a,true)&layers[j];
  int matched[128];fill(matched,matched+N,-1);vector<pair<int,int>>order;for(int j=1;j<L;j++)order.emplace_back(pop(back[j]),j);sort(order.begin(),order.end());
  U occupied=0;
  auto aug=[&](auto&&self,int j,U&seen)->bool{
   U q=back[j]&~seen,free=q&~occupied;
   if(free){int v=first(free);matched[v]=j;occupied|=bit(v);return true;}
   while(q){int v=first(q);q&=q-1;if(seen&bit(v))continue;seen|=bit(v);if(self(self,matched[v],seen)){matched[v]=j;return true;}}
   return false;
  };
  for(auto [num,j]:order){U seen=0;if(!aug(aug,j,seen)){matchcut++;return false;}}
  U revAdj[128]={},free=0,assigned=0;
  for(int r=0;r<N;r++)if(matched[r]<0)free|=bit(r);else{assigned|=bit(r);U v=back[matched[r]];while(v){int u=first(v);v&=v-1;revAdj[u]|=bit(r);}}
  auto reverseReach=[&](U seed){U front=seed,seen=front;while(front){U nx=0;while(front){int v=first(front);front&=front-1;nx|=revAdj[v];}front=nx&~seen;seen|=front;}return seen;};
  U toFree=reverseReach(free),residual=assigned&~toFree;bool changed=false;
  // In the alternating graph the current matched edge r->v is allowed
  // iff v reaches a free right vertex or v and r lie on a directed cycle.
  // Compute SCCs once on the residual graph, rather than one reverse BFS
  // per assigned vertex. Reverse adjacency has exactly the same SCCs.
  int comp[128],idx[128],low[128],stack[128],top=0,clock=0,nc=0;
  U on=0,cmask[128]={};fill(comp,comp+N,-1);fill(idx,idx+N,-1);
  auto tarjan=[&](auto&&self,int u)->void{
   idx[u]=low[u]=clock++;stack[top++]=u;on|=bit(u);
   U q=revAdj[u]&residual;while(q){int v=first(q);q&=q-1;if(idx[v]<0){self(self,v);low[u]=min(low[u],low[v]);}else if(on&bit(v))low[u]=min(low[u],idx[v]);}
   if(low[u]==idx[u]){int v;do{v=stack[--top];on&=~bit(v);comp[v]=nc;cmask[nc]|=bit(v);}while(v!=u);nc++;}
  };
  U q=residual;while(q){int u=first(q);q&=q-1;if(idx[u]<0)tarjan(tarjan,u);}
  for(int r=0;r<N;r++)if(matched[r]>=0){
   int j=matched[r];U supported=back[j]&(toFree|(comp[r]<0?U(0):cmask[comp[r]]));
   if(!supported)abort();
   if(supported!=back[j])changed=true;
   allowed_at[j]=supported;
  }
  if(!changed){for(int j=0;j<=L;j++)domains[j]=back[j];domains[0]=1;break;}
 }
 return true;
}

// Unit-style propagation of every one-edge shortcut through guaranteed
// walks, not only the edges of one currently short available path.
// If adding an edge would compose guaranteed prefix/suffix into <L,
// ALL its enabling guards are forbidden in every completion.
bool propagate(S&s){
 while(true){
  auto m=guaranteed(s);int F[128],R[128];distances(m,0,F);
  if(F[goal]<L)return false;
  distances(m,goal,R,true);
  uint16_t bad[14]={};
  for(int u=0;u<N;u++)if(F[u]<255)for(int i=0;i<n;i++){
   int v=u^(1<<i),e=2*i+(v>>i&1);
   if(F[u]+1+R[v]<L)bad[e]|=truth[u];
  }
  bool changed=false;
  for(int e=0;e<2*n;e++)if(bad[e]&s.a[e]){
   changed=true;propdeleted+=__builtin_popcount(bad[e]&s.a[e]);
   if(!del(s,e,bad[e]))return false;
  }
  if(!changed)return true;
  // Clause shrinkage can imply further edges, thus rerun to fixed point.
 }
}

// Propagate the causal matching rather than only checking feasibility.
// Supported left/right assignments follow from alternating reachability
// and SCCs. A matched right slot outside the free-reachable set is used
// in every full matching, so a forced witness time must use an essential
// guard compatible with at least one supported earlier flip.
long long causalGACQueries=0,causalGACCuts=0,causalEffectCuts=0,causalEdgeCuts=0,causalForced=0,causalDomainCuts=0;
bool causalFilter(S const&s,Mask const&a,U*domain,Mask*tr,unsigned*forcedP){
 for(int j=0;j<L;j++){
  forcedP[j]=0;
  for(int i=0;i<n;i++){int d=1<<i;tr[j][2*i]=domain[j]&a[2*i]&(domain[j+1]<<d);tr[j][2*i+1]=domain[j]&a[2*i+1]&(domain[j+1]>>d);}
 }
 if(L<=n||L+n>128)return true;
 U essential[14][14]={};
 for(int e=0;e<2*n;e++){unsigned p=s.a[e];while(p){
  int k=__builtin_ctz(p);p&=p-1;if(k/2==e/2)continue;
  U other=0;for(int j=0;j<s.k[e];j++)if(!(s.cl[e][j]>>k&1))other|=INT[s.cl[e][j]];
  essential[e][k]=a[e]&T[k]&~other;
 }}
 unsigned effects[129]={};U causalTimes[14]={};int noPotential=0;
 for(int j=0;j<L;j++){
  unsigned guards=0;
  for(int e=0;e<2*n;e++)if(tr[j][e]){
   effects[j]|=1u<<e;unsigned p=s.a[e]&~guards;
   while(p){int k=__builtin_ctz(p);p&=p-1;if(tr[j][e]&essential[e][k])guards|=1u<<k;}
  }
  if(!guards)noPotential++;while(guards){int p=__builtin_ctz(guards);guards&=guards-1;causalTimes[p]|=bit(j);}
 }
 if(noPotential>n){causalGACCuts++;return false;}
 U choices[129]={},byEffect[129][14]={};int next[7],nextFalse[14];fill(next,next+n,L);fill(nextFalse,nextFalse+2*n,L+1);
 unsigned finalSigns=0;for(int p=0;p<2*n;p++)if(domain[L]&T[p])finalSigns|=1u<<p;else nextFalse[p]=L;
 for(int t=L-1;t>=0;t--){
  unsigned q=effects[t];while(q){
   int e=__builtin_ctz(q);q&=q-1;int i=e/2,end=min(next[i],nextFalse[e]);
   U lo=t+1<128?(~U(0)<<(t+1)):0,hi=end<128?(bit(end)-1):~U(0);
   U opts=causalTimes[e]&lo&hi;
   if(next[i]==L&&nextFalse[e]>L&&(finalSigns>>e&1))opts|=bit(L+i);
   byEffect[t][e]=opts;choices[t]|=opts;
  }
  if(!choices[t]){causalGACCuts++;return false;}
  if(effects[t]){int p=__builtin_ctz(effects[t]),i=p/2;if((effects[t]&~(3u<<(2*i)))==0)next[i]=t;}
  for(int p=0;p<2*n;p++)if(!(domain[t]&T[p]))nextFalse[p]=t;
 }
 causalGACQueries++;
 int R=L+n,K=allused?R:L,matched[128];fill(matched,matched+R,-1);U occupied=0;
 U witnessMask=L<128?bit(L)-1:~U(0);
 // If every variable is used, every final slot must be occupied by a
 // real flip. Add n dummy flips that can consume only witness slots.
 // A full square matching enforces the final-slot lower quotas.
 if(allused)for(int j=L;j<K;j++)choices[j]=witnessMask;
 vector<pair<int,int>> order;for(int t=0;t<K;t++)order.emplace_back(pop(choices[t]),t);sort(order.begin(),order.end());
 auto aug=[&](auto&&self,int t,U&seen)->bool{
  U q=choices[t]&~seen,free=q&~occupied;if(free){int v=first(free);matched[v]=t;occupied|=bit(v);return true;}
  while(q){int v=first(q);q&=q-1;if(seen&bit(v))continue;seen|=bit(v);if(self(self,matched[v],seen)){matched[v]=t;return true;}}return false;
 };
 for(auto [_,t]:order){U seen=0;if(!aug(aug,t,seen)){causalGACCuts++;return false;}}
 U revAdj[128]={},free=0;
 for(int r=0;r<R;r++)if(matched[r]<0)free|=bit(r);else{U q=choices[matched[r]];while(q){int v=first(q);q&=q-1;revAdj[v]|=bit(r);}}
 auto reverseReach=[&](U seed){U fr=seed,seen=fr;while(fr){U nx=0;while(fr){int v=first(fr);fr&=fr-1;nx|=revAdj[v];}fr=nx&~seen;seen|=fr;}return seen;};
 U toFree=reverseReach(free),residual=occupied&~toFree;
 int comp[128],idx[128],low[128],stack[128],top=0,clock=0,nc=0;U on=0,cmask[128]={};fill(comp,comp+R,-1);fill(idx,idx+R,-1);
 auto tarjan=[&](auto&&self,int u)->void{idx[u]=low[u]=clock++;stack[top++]=u;on|=bit(u);U q=revAdj[u]&residual;while(q){int v=first(q);q&=q-1;if(idx[v]<0){self(self,v);low[u]=min(low[u],low[v]);}else if(on&bit(v))low[u]=min(low[u],idx[v]);}if(low[u]==idx[u]){int v;do{v=stack[--top];on&=~bit(v);comp[v]=nc;cmask[nc]|=bit(v);}while(v!=u);nc++;}};
 U q=residual;while(q){int u=first(q);q&=q-1;if(idx[u]<0)tarjan(tarjan,u);}
 U supported[129]={};for(int r=0;r<R;r++)if(matched[r]>=0)supported[matched[r]]=choices[matched[r]]&(toFree|(comp[r]<0?U(0):cmask[comp[r]]));
  U forced=residual&witnessMask;
 if(allused){U dummy=0;for(int j=L;j<K;j++)dummy|=supported[j];forced=witnessMask&~dummy;}
 causalForced+=pop(forced);
 bool changed=false;
 for(int t=0;t<L;t++)for(int e=0;e<2*n;e++)if(tr[t][e]){
  U sup=byEffect[t][e]&supported[t];
  if(!sup){causalEffectCuts++;tr[t][e]=0;changed=true;}
  else{U q=sup&forced;while(q){int j=first(q);q&=q-1;forcedP[j]|=1u<<e;}}
 }
 q=forced;while(q){int j=first(q);q&=q-1;if(!forcedP[j])abort();
  unsigned possible=0;
  for(int e=0;e<2*n;e++)if(tr[j][e]){
   U allowed=0;unsigned p=forcedP[j];while(p){int k=__builtin_ctz(p);p&=p-1;U z=tr[j][e]&essential[e][k];if(z){allowed|=z;possible|=1u<<k;}}
   if(allowed!=tr[j][e]){causalEdgeCuts+=pop(tr[j][e])-pop(allowed);tr[j][e]=allowed;changed=true;}
  }
  forcedP[j]=possible;if(!possible){causalGACCuts++;return false;}
 }
 if(changed){
  U fr=domain[0];for(int j=0;j<L;j++){fr=step(fr,tr[j])&domain[j+1];if(!fr){causalGACCuts++;return false;}causalDomainCuts+=pop(domain[j+1])-pop(fr);domain[j+1]=fr;}
  fr=domain[L];for(int j=L-1;j>=0;j--){fr=step(fr,tr[j],true)&domain[j];if(!fr){causalGACCuts++;return false;}causalDomainCuts+=pop(domain[j])-pop(fr);domain[j]=fr;}
  for(int j=0;j<L;j++)for(int i=0;i<n;i++){int d=1<<i;tr[j][2*i]&=domain[j]&(domain[j+1]<<d);tr[j][2*i+1]&=domain[j]&(domain[j+1]>>d);}
 }
 return true;
}
int waypoint(S&s,Mask const&m,U const*input){
 U domain[129];copy(input,input+L+1,domain);
 int H[128],J[128];distances(m,0,H);distances(m,goal,J,true);
 int FF[128][128],RR[128][128];bool cached[128]={};
 auto a0=avail(s);
 for(int iteration=0;iteration<8;iteration++){
  for(int j=1;j<L;j++)if(pop(domain[j])<=3){int maxF[128]={},maxR[128]={};U q=domain[j];if(!q)return -1;
   while(q){int u=first(q);q&=q-1;if(!cached[u]){distances(m,u,FF[u]);distances(m,u,RR[u],true);cached[u]=true;}
    for(int v=0;v<N;v++){maxF[v]=max(maxF[v],FF[u][v]);maxR[v]=max(maxR[v],RR[u][v]);}}
   for(int v=0;v<N;v++){H[v]=min(H[v],j+maxF[v]);J[v]=min(J[v],L-j+maxR[v]);}
  }
  if(H[goal]<L||J[0]<L)return -1;
  bool tighter=false;for(int j=1;j<L;j++){U q=domain[j],rem=0;while(q){int u=first(q);q&=q-1;if(H[u]<j||J[u]<L-j)rem|=bit(u);}if(rem){tighter=true;domain[j]&=~rem;if(!domain[j])return -1;}}
  if(!tighter)break;
  U fr=1;for(int j=1;j<=L;j++){fr=step(fr,a0)&domain[j];domain[j]=fr;if(!fr)return -1;}
  fr=bit(goal);for(int j=L-1;j>=1;j--){fr=step(fr,a0,true)&domain[j];domain[j]=fr;if(!fr)return -1;}
  // Check Hall feasibility after additional narrowing.
  int matched[128];fill(matched,matched+N,-1);vector<pair<int,int>>order;
  for(int j=1;j<L;j++)order.emplace_back(pop(domain[j]),j);sort(order.begin(),order.end());
  auto aug=[&](auto&&self,int j,U&seen)->bool{U q=domain[j]&~seen;while(q){int v=first(q);q&=q-1;if(seen&bit(v))continue;seen|=bit(v);if(matched[v]<0||self(self,matched[v],seen)){matched[v]=j;return true;}}return false;};
  for(auto [num,j]:order){U seen=0;if(!aug(aug,j,seen))return -1;}
 }
 bool changed=false;
 uint16_t bad[14]={};
 for(int u=0;u<N;u++)if(H[u]<255)for(int i=0;i<n;i++){int v=u^(1<<i),e=2*i+(v>>i&1);if(H[u]+1+J[v]<L)bad[e]|=truth[u];}
 for(int e=0;e<2*n;e++)if(bad[e]&s.a[e]){changed=true;waydeleted+=__builtin_popcount(bad[e]&s.a[e]);if(!del(s,e,bad[e]))return -1;}
 // Every layer-to-layer transition must use one edge. If all remaining
 // choices have the same effect, their union of guards is a required OR.
 auto a=avail(s);Mask sources[129];unsigned forcedP[129]={};if(!causalFilter(s,a,domain,sources,forcedP))return -1;U possible_source[14]={};
 // Guard unions are needed only for an actual required-effect clause.
 // OR over source-state masks first, then inspect each available literal
 // once, instead of computing all 14 guard unions at every layer.
 auto guardmask=[&](int e,U z){uint16_t out=0;unsigned p=s.a[e];while(p){int k=__builtin_ctz(p);p&=p-1;if(z&T[k])out|=1u<<k;}return out;};
 auto req=[&](int e,uint16_t guards)->bool{
  guards&=s.a[e];bool implied=false;for(int k=0;k<s.k[e];k++)if((s.cl[e][k]&guards)==s.cl[e][k])implied=true;
  if(!implied){if(!addcl(s,e,guards))return false;changed=true;wayclauses++;}return true;
 };
 for(int j=0;j<L;j++){
  int which=-1,count=0;
  for(int e=0;e<2*n;e++)if(sources[j][e]){which=e;count++;possible_source[e]|=sources[j][e];}
  if(!count)return -1;
  if(count==1){uint16_t guards=guardmask(which,sources[j][which]);if(forcedP[j])guards&=forcedP[j];if(!req(which,guards))return -1;}
 }
 // If the value of a bit is fixed at two times to opposite values,
 // some transition setting the later value must occur in that interval.
 // The union of available guards for that effect over the intervening
 // candidate edges is another necessary monotone OR clause.
 uint16_t possible[129]={};for(int j=0;j<=L;j++){
  U z=domain[j];if(pop(z)==1){possible[j]=truth[first(z)];continue;}
  for(int p=0;p<2*n;p++)if(z&T[p])possible[j]|=1u<<p;
 }
 for(int i=0;i<n;i++){int last=0,sign=0;
  for(int j=1;j<=L;j++){
   int signs=(possible[j]>>(2*i))&3;
   int sgn=signs==3?-1:signs==1?0:1;
   if(sgn<0)continue;
   if(sgn!=sign){int e=2*i+sgn;U src=0;for(int t=last;t<j;t++)src|=sources[t][e];if(!req(e,guardmask(e,src)))return -1;}
   last=j;sign=sgn;
  }
 }
 // A shortest-plan segment with d varying coordinates is itself a
 // shortest plan of a d-variable task (fix other guards appropriately).
 // At lengths M_d+1 every segment needs d+1 distinct changing bits.
 // Use the exact small maxima only when explicitly enabled; otherwise
 // use the universal 2^d-1 bound.
 int M[8]={0,1,3,7,15,31,63,127};if(allused){M[5]=29;M[6]=39;}
 // Range OR is idempotent. A sparse table gives the union of possible
 // literals on any contiguous layer interval in O(1). Both signs present
 // exactly means the coordinate may vary; no per-literal prefix counters.
 uint16_t tab[8][129]={};copy(possible,possible+L+1,tab[0]);
 for(int k=1;(1<<k)<=L+1;k++)for(int j=0;j+(1<<k)<=L+1;j++)tab[k][j]=tab[k-1][j]|tab[k-1][j+(1<<(k-1))];
 for(int d=1;d<n;d++){int len=M[d]+1;if(len>L)break;int k=31-__builtin_clz((unsigned)(len+1));
  for(int l=0;l+len<=L;l++){int r=l+len;
   unsigned mask=tab[k][l]|tab[k][r+1-(1<<k)],vary=(mask&(mask>>1)&0x5555u);
   int varying=__builtin_popcount(vary);if(varying<=d){subcut++;return -1;}
   if(varying!=d+1)continue;
   for(int i=0;i<n;i++)if(vary>>(2*i)&1){
    int need=0;int x=(possible[l]>>(2*i))&3,y=(possible[r]>>(2*i))&3;
    if(x==2)need|=1;else if(x==1)need|=2;
    if(y==2)need|=2;else if(y==1)need|=1;
    for(int sign=0;sign<2;sign++)if(need>>sign&1){int e=2*i+sign;U src=0;for(int j=l;j<r;j++)src|=sources[j][e];long long old=wayclauses;if(!req(e,guardmask(e,src))){subcut++;return -1;}subclauses+=wayclauses-old;}
   }
  }
 }
 // WLOG use an inclusion-minimal rule set preserving an exact L-geodesic.
 // Then every chosen rule exclusively enables at least one transition
 // on that geodesic, otherwise remove it while retaining the path and
 // not shortening its distance. This is valid for the full rule
 // space or arbitrary-deletion templates, NOT fixed-exterior families.
 // Exclude rules that cannot exclusively support any layer transition.
 for(int e=0;e<2*n;e++){
  uint16_t bad=0;unsigned p=s.a[e];
  while(p){int k=__builtin_ctz(p);p&=p-1;
   U possible=possible_source[e]&T[k];
   if(possible){
    U guaranteed_without=0;
    for(int j=0;j<s.k[e];j++)if(!(s.cl[e][j]>>k&1))guaranteed_without|=INT[s.cl[e][j]];
    possible&=~guaranteed_without;
   }
   if(!possible)bad|=1u<<k;
  }
  if(bad){mindeleted+=__builtin_popcount(bad);changed=true;if(!del(s,e,bad)){mincut++;return -1;}}
 }
 return changed?1:0;
}
// Find a short walk containing exactly two unguaranteed transitions,
// not necessarily an overall shortest walk. All other edges guaranteed;
// hence only TWO edge-deletion branches are necessary. Multi-source
// distance propagation through the guaranteed graph, carrying the first
// optional edge. One-optional walks already handled by propagation.
vector<Move> two_optional(S const&s,Mask const&a,Mask const&m){
 int H[128],J[128],D[128],origU[128],origE[128];distances(m,0,H);distances(m,goal,J,true);fill(D,D+N,255);U bucket[129]={};
 for(int u=0;u<N;u++)if(H[u]+1<L)for(int i=0;i<n;i++){
  int v=u^(1<<i),e=2*i+(v>>i&1);if((a[e]&bit(u))&&!(m[e]&bit(u))&&H[u]+1<D[v]){
   D[v]=H[u]+1;origU[v]=u;origE[v]=e;bucket[D[v]]|=bit(v);}
 }
 for(int t=1;t+1<L;t++){U q=bucket[t];while(q){int u=first(q);q&=q-1;if(D[u]!=t)continue;
  for(int i=0;i<n;i++){int v=u^(1<<i),e=2*i+(v>>i&1);
   if(m[e]&bit(u)){if(t+1<D[v]){D[v]=t+1;origU[v]=origU[u];origE[v]=origE[u];bucket[t+1]|=bit(v);}}
   else if((a[e]&bit(u))&&t+1+J[v]<L){
    Move x{origE[u],uint16_t(s.a[origE[u]]&truth[origU[u]]),0},y{e,uint16_t(s.a[e]&truth[u]),0};
    if(x.e==y.e&&x.g==y.g)return {x};
    return {x,y};
   }
  }
 }}
 return {};
}
bool dfs(S const&input){
 S s=input;if(allused){for(int i=0;i<n;i++)if(!addcl(s,2*i+1,s.a[2*i+1])||(!(goal>>i&1)&&!addcl(s,2*i,s.a[2*i])))return false;}
 int reset=0;for(int i=0;i<n;i++)reset+=s.a[2*i]!=0;if(reset<minreset)return false;if(reset==minreset)for(int i=0;i<n;i++)if(s.a[2*i]&&!addcl(s,2*i,s.a[2*i]))return false;
 if(stopped||interrupted||(limit&&nodes>=limit)){stopped=true;pending.push_back(s);return false;}nodes++;if(!propagate(s)){propcut++;return false;}if(nodes%1000000==0)cout<<"PROGRESS nodes "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" propdeleted "<<propdeleted<<" waydeleted "<<waydeleted<<" wayclauses "<<wayclauses<<" mindeleted "<<mindeleted<<" subclauses "<<subclauses<<" twocuts "<<twocuts<<" requirecuts "<<requirecuts<<" causalGAC "<<causalGACCuts<<"/"<<causalGACQueries<<" causalEffects "<<causalEffectCuts<<" causalEdges "<<causalEdgeCuts<<" forced "<<causalForced<<" causalDomains "<<causalDomainCuts<<endl;
 auto a=avail(s);int D[128];distances(a,0,D);int d=D[goal];if(d==255){unreachable++;return false;}if(d>best){best=d;if(best>=L-2)cout<<"BEST "<<best<<" goal "<<goal<<" nodes "<<nodes<<endl;}
 if(d>=L){output(node(s),goal,d);return true;}
 auto m=guaranteed(s);if(gd(m)<L){guaranteedcut++;return false;}U domains[129]={};if(!windowok(a,m,D,domains)){windowcut++;return false;}int wp=waypoint(s,m,domains);if(wp<0){waycut++;return false;}if(wp>0)return dfs(s);
 auto opts=support(s,a,m,D);if(opts.empty())abort();
 if(opts.size()>2){auto q=two_optional(s,a,m);if(!q.empty()){opts=move(q);twocuts++;}}
 for(auto op:opts){S trial=s;if(!addcl(trial,op.e,op.g)||gd(guaranteed(trial))<L){requirecuts++;if(!del(s,op.e,op.g))return false;return dfs(s);}}

 S parent=s;auto H=autos(s);vector<Move>live;
 for(auto op:opts){S child=parent;if(!del(child,op.e,op.g)||gd(avail(child))==255){forced++;if(!require_orbit(parent,op.e,op.g,H)){invalid++;return false;}continue;}
  int nd=gd(avail(child));if(nd>=L){output(node(child),goal,nd);return true;}
  op.score=nd*32+__builtin_popcount(op.g);live.push_back(op);
 }
 sort(live.begin(),live.end(),[](Move const&a,Move const&b){return a.score>b.score;});
 for(auto op:live){
  S child=parent;
  // Once interrupted, save every unvisited partition of this branch.
  // The orbit representative is saved rather than proved impossible;
  // requiring the full orbit in other siblings loses no solution modulo
  // the parent automorphisms, just separates the regions.
  if(del(child,op.e,op.g)){if(stopped)pending.push_back(child);else if(dfs(child))return true;}else invalid++;
  if(!require_orbit(parent,op.e,op.g,H)){invalid++;return false;}
 }
 return false;
}

void stop_signal(int){interrupted=1;}
void save_pending(string const&path,vector<S>const&states){
 string tmp=path+".tmp";ofstream f(tmp);f<<n<<" "<<L<<" "<<goal<<" "<<allused<<" "<<states.size()<<"\n";
 for(auto&s:states){for(int e=0;e<2*n;e++){f<<s.a[e]<<" "<<int(s.k[e]);for(int i=0;i<s.k[e];i++)f<<" "<<s.cl[e][i];f<<"\n";}}
 f.close();if(!f)abort();if(rename(tmp.c_str(),path.c_str()))abort();
}
vector<S> load_pending(string const&path,int g){
 ifstream f(path);int nn,ll,gg,au,ss;f>>nn>>ll>>gg>>au>>ss;if(!f||nn!=n||ll!=L||gg!=g||au!=allused||ss<0)abort();vector<S>v(ss);
 for(auto&s:v)for(int e=0;e<2*n;e++){int k;f>>s.a[e]>>k;if(k<0||k>64)abort();s.k[e]=k;for(int i=0;i<k;i++)f>>s.cl[e][i];}if(!f)abort();return v;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);L=atoi(argv[2]);N=1<<n;full=N==128?~U(0):(bit(N)-1);EVEN=0;for(int u=0;u<N;u++)if(!(__builtin_popcount((unsigned)u)&1))EVEN|=bit(u);for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 INT[0]=full;for(int m=1;m<(1<<(2*n));m++){int p=__builtin_ctz(m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
 S s;if(string(argv[3])=="full"){for(int e=0;e<2*n;e++)s.a[e]=((1u<<(2*n))-1)&~(1u<<e);}else{ifstream f(argv[3]);int p,e;while(f>>p>>e)s.a[e]|=1u<<p;}
 auto start=chrono::steady_clock::now();vector<int>gs;for(int g=1;g<N;g++)if(__builtin_popcount(g)%2==L%2)gs.push_back(g);if(argc>4&&atoi(argv[4])>=0){gs.clear();gs.push_back(atoi(argv[4]));}if(argc>5)limit=atoll(argv[5]);allused=argc>6&&atoi(argv[6]);while(minreset<n&&((n-minreset+1)*(1<<minreset)-1)<L)minreset++;cout<<"minreset "<<minreset<<" allused "<<allused<<endl;
 int fullD[128];distances(avail(s),0,fullD);sort(gs.begin(),gs.end(),[&](int a,int b){return fullD[a]>fullD[b];});
 string ck=argc>7?argv[7]:"";if(!ck.empty()&&gs.size()!=1)abort();signal(SIGTERM,stop_signal);signal(SIGINT,stop_signal);signal(SIGUSR1,stop_signal);
 for(int g:gs){goal=g;long long old=nodes;vector<S>work={s};if(!ck.empty()&&ifstream(ck).good()){work=load_pending(ck,g);cout<<"Resumed "<<work.size()<<" states"<<endl;}
  for(int i=0;i<(int)work.size();i++){if(stopped)pending.push_back(work[i]);else if(dfs(work[i]))return 0;}
  cout<<"goal "<<g<<" nodes "<<nodes-old<<" total "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" propdeleted "<<propdeleted<<" waydeleted "<<waydeleted<<" wayclauses "<<wayclauses<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" causalGAC "<<causalGACCuts<<"/"<<causalGACQueries<<" causalEffects "<<causalEffectCuts<<" causalEdges "<<causalEdgeCuts<<" forced "<<causalForced<<" causalDomains "<<causalDomainCuts<<endl;
  if(stopped){if(!ck.empty()){save_pending(ck,pending);cout<<"CHECKPOINT "<<pending.size()<<" states saved"<<endl;}cout<<"UNKNOWN interrupted or node limit"<<endl;return 0;}
  if(!ck.empty())save_pending(ck,{});
 }
 cout<<"EXHAUSTED all template subsets for requested goals; nodes "<<nodes<<" max "<<best<<endl;
}
