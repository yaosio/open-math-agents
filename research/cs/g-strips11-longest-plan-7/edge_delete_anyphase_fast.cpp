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
 for(int h=1;h<=D[goal];h++)for(int v=0;v<N;v++)if(D[v]==h){
  for(int i=0;i<n;i++){int u=v^(1<<i),e=2*i+(v>>i&1);if(D[u]!=h-1||!(a[e]&bit(u)))continue;int cost=c[u]+(!(m[e]&bit(u)));if(cost<c[v]){c[v]=cost;par[v]=u;pe[v]=e;}}
 }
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
// If m coordinates can never reset in the available graph, every
// completing geodesic visits each phase (assignment of those bits)
// at most once. Each within-phase segment is itself a shortest task
// on k=n-m variables, length <=M_k. Tighten by guaranteed within-phase
// distances and by available-distance/parity feasibility. Max-plus DP
// through the phase DAG gives upper labels for every path vertex.
#include "cube4_anycatalog_fast.h"
Cube4AnyCatalog cat4;
long long phasecut=0,phasequeries=0;
void restricted_dist(Mask const&m,int u,U mask,int*d,bool rev){
 fill(d,d+N,255);U fr=bit(u),seen=fr;int t=0;while(fr){U q=fr;while(q){int v=first(q);q&=q-1;d[v]=t;}fr=step(fr,m,rev)&mask&~seen;seen|=fr;t++;}
}
bool phasebounds(Mask const&a,Mask const&m,int*H,int*J){
 int mono=0;for(int i=0;i<n;i++)if(!a[2*i])mono|=1<<i;
 int k=n-__builtin_popcount(mono),mm=n-k,M[8]={0,1,3,7,15,31,63,127};if(allused){M[5]=29;M[6]=39;}
 if(mm<2||((mm+1)*M[k]+mm)>L+15)return true;
 if((goal&mono)!=mono&&allused)return false;
 phasequeries++;
 U phase[128]={};for(int u=0;u<N;u++)if((u&mono&~goal)==0)phase[u&mono]|=bit(u);
 // On four-variable phases, look up necessary geodesic patterns in the
 // projected maximal rule template. Any actual projected rule is among
 // the unary rules whose transitions are contained in the available
 // phase graph; allowing additional such rules is a safe relaxation.
 int phasecap[128];fill(phasecap,phasecap+N,M[k]);bool usecat=k==4&&cat4.ready;
 if(usecat){
  int vars[4],z=0;for(int i=0;i<n;i++)if(!(mono>>i&1))vars[z++]=i;
  uint16_t LT[8]={};for(int u=0;u<16;u++)for(int p=0;p<8;p++)if((u>>(p/2)&1)==p%2)LT[p]|=1u<<u;
  for(int q=0;q<N;q++)if(phase[q]){
   int global[16];for(int u=0;u<16;u++){int v=q;for(int i=0;i<4;i++)if(u>>i&1)v|=1<<vars[i];global[u]=v;}
   array<uint8_t,8>A{};for(int e=0;e<8;e++){uint16_t trans=0;int ge=2*vars[e/2]+e%2;for(int u=0;u<16;u++)if(a[ge]&bit(global[u]))trans|=1u<<u;
    for(int p=0;p<8;p++)if(p!=e&&((LT[p]&LT[e^1])&~trans)==0)A[e]|=1u<<p;}
   phasecap[q]=cat4.cap(A);
  }
  int pp[128];fill(pp,pp+N,-1000);pp[0]=phasecap[0];
  for(int r=0;r<mm;r++)for(int q=0;q<N;q++)if(phase[q]&&__builtin_popcount(q)==r)
   for(int i=0;i<n;i++)if((mono>>i&1)&&!(q>>i&1)){int v=q|1<<i;if(phase[v])pp[v]=max(pp[v],pp[q]+1+phasecap[v]);}
  if(pp[goal&mono]<L){phasecut++;return false;}
 }
 auto run=[&](bool rev,int*bound){
  int entry[128];fill(entry,entry+N,-1000);fill(bound,bound+N,-1000);entry[rev?goal:0]=0;
  for(int r=0;r<=mm;r++)for(int q=0;q<N;q++)if((q&~mono)==0&&phase[q]&&__builtin_popcount(q)==(rev?mm-r:r)){
   U members=phase[q];U z=members;while(z){int u=first(z);z&=z-1;if(entry[u]<0)continue;
    int F[128],G[128];restricted_dist(a,u,members,F,rev);restricted_dist(m,u,members,G,rev);
    U vv=members;while(vv){int v=first(vv);vv&=vv-1;if(F[v]==255)continue;int cap=min(phasecap[q],G[v]);if((cap^__builtin_popcount(u^v))&1)cap--;if(F[v]<=cap)bound[v]=max(bound[v],entry[u]+cap);}
   }
   U vv=members;while(vv){int v=first(vv);vv&=vv-1;if(bound[v]<0)continue;for(int i=0;i<n;i++)if(mono>>i&1){int w=v^(1<<i);if(!rev){if(v>>i&1)continue;if(a[2*i+1]&bit(v))entry[w]=max(entry[w],bound[v]+1);}
      else{if(!(v>>i&1))continue;if(a[2*i+1]&bit(w))entry[w]=max(entry[w],bound[v]+1);}}}
  }
 };
 int A[128],B[128];run(false,A);if(A[goal]<L){phasecut++;return false;}run(true,B);if(B[0]<L){phasecut++;return false;}
 for(int u=0;u<N;u++){H[u]=min(H[u],A[u]);J[u]=min(J[u],B[u]);}
 return true;
}
// A shortest path in a subgraph cannot leave an AVAILABLE SCC and
// return. Every available SCC fixes all coordinates outside its varying
// support d; any geodesic segment contained in it is itself shortest in
// a d-variable task, length <=M_d. Weight SCC by at most M_d+1 distinct
// vertices (also size and parity); longest condensation path bounds
// total vertices, and prefix/suffix component capacities bound times.
long long dagcut=0,dagtight=0;
bool available_scc_bounds(Mask const&a,int const*F,int const*R,int*H,int*J){
 U corridor=0;for(int u=0;u<N;u++)if(F[u]!=255&&R[u]!=255)corridor|=bit(u);
 int idx[128],low[128],comp[128],st[128],sp=0,tm=0,nc=0,caps[128]={};U on=0,groups[128]={},edges[128]={};
 fill(idx,idx+N,-1);fill(comp,comp+N,-1);
 int M[8]={0,1,3,7,15,31,63,127};if(allused){M[5]=29;M[6]=39;}
 auto dfs=[&](auto&&self,int u)->void{
  idx[u]=low[u]=tm++;st[sp++]=u;on|=bit(u);U q=step(bit(u),a)&corridor;
  while(q){int v=first(q);q&=q-1;if(idx[v]<0){self(self,v);low[u]=min(low[u],low[v]);}else if(on&bit(v))low[u]=min(low[u],idx[v]);}
  if(low[u]==idx[u]){int v,vars=0,even=0,odd=0;U G=0;do{v=st[--sp];on&=~bit(v);comp[v]=nc;G|=bit(v);vars|=u^v;if(__builtin_popcount(v)&1)odd++;else even++;}while(v!=u);
   groups[nc]=G;caps[nc]=min({even+odd,2*min(even,odd)+1,M[__builtin_popcount(vars)]+1});nc++;
  }
 };
 dfs(dfs,0);
 if(nc==1){if(caps[0]<=L){dagcut++;return false;}return true;}
 for(int c=0;c<nc;c++){U q=step(groups[c],a)&corridor&~groups[c];while(q){int v=first(q);q&=q-1;edges[c]|=bit(comp[v]);}}
 int fw[128],bw[128];fill(fw,fw+nc,-1000);fill(bw,bw+nc,-1000);fw[comp[0]]=caps[comp[0]];bw[comp[goal]]=caps[comp[goal]];
 for(int c=nc-1;c>=0;c--){U q=edges[c];while(q){int v=first(q);q&=q-1;if(fw[c]>0)fw[v]=max(fw[v],fw[c]+caps[v]);}}
 if(fw[comp[goal]]<=L){dagcut++;return false;}
 for(int c=0;c<nc;c++){U q=edges[c];while(q){int v=first(q);q&=q-1;if(bw[v]>0)bw[c]=max(bw[c],caps[c]+bw[v]);}}
 bool improve=false;for(int u=0;u<N;u++)if(corridor&bit(u)){int c=comp[u];if(H[u]>fw[c]-1||J[u]>bw[c]-1)improve=true;H[u]=min(H[u],fw[c]-1);J[u]=min(J[u],bw[c]-1);}
 dagtight+=improve;return true;
}
bool windowok(Mask const&a,Mask const&m,int const*F,U*domains){
 int R[128],H[128],J[128];distances(a,goal,R,true);
 // Cheap parity capacity of available start->goal corridor.
 int same=0,opp=0;
 for(int u=0;u<N;u++)if(F[u]!=255&&R[u]!=255){if(__builtin_popcount(u)%2)opp++;else same++;}
 if(min(2*same-1,2*opp)<L)return false;
 distances(m,0,H);distances(m,goal,J,true);if(!available_scc_bounds(a,F,R,H,J)||!phasebounds(a,m,H,J))return false;
 U add_at[130]={},remove_at[130]={};int lo[128],hi[128];U parity[2]={};
 for(int u=0;u<N;u++){
  parity[__builtin_popcount(u)%2]|=bit(u);
  lo[u]=max(F[u],L-J[u]);hi[u]=min(H[u],L-R[u]);
  if(u==0)lo[u]=hi[u]=0;else if(u==goal)lo[u]=hi[u]=L;
  else{lo[u]=max(1,lo[u]);hi[u]=min(L-1,hi[u]);}
  if(lo[u]<=hi[u]&&hi[u]>=0&&lo[u]<=L){add_at[lo[u]]|=bit(u);remove_at[hi[u]+1]|=bit(u);}
 }
 // Assign distinct vertices to all positions using interval matching.
 // Earliest-deadline eligible choice for each parity is optimal.
 U active=0,used=0;U layers[129]={},allowed_at[129]={};
 for(int j=0;j<=L;j++){
  active|=add_at[j];active&=~remove_at[j];allowed_at[j]=active&parity[j%2];
  U opts=allowed_at[j]&~used;if(!opts)return false;
  int u=-1,h=1000;while(opts){int v=first(opts);opts&=opts-1;if(hi[v]<h){u=v;h=hi[v];}}
  used|=bit(u);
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
  auto aug=[&](auto&&self,int j,U&seen)->bool{U q=back[j]&~seen;while(q){int v=first(q);q&=q-1;if(seen&bit(v))continue;seen|=bit(v);if(matched[v]<0||self(self,matched[v],seen)){matched[v]=j;return true;}}return false;};
  for(auto [num,j]:order){U seen=0;if(!aug(aug,j,seen)){matchcut++;return false;}}
  U revAdj[128]={},free=0,assigned=0;
  for(int r=0;r<N;r++)if(matched[r]<0)free|=bit(r);else{assigned|=bit(r);U v=back[matched[r]];while(v){int u=first(v);v&=v-1;revAdj[u]|=bit(r);}}
  auto reverseReach=[&](U seed){U front=seed,seen=front;while(front){U nx=0;while(front){int v=first(front);front&=front-1;nx|=revAdj[v];}front=nx&~seen;seen|=front;}return seen;};
  U toFree=reverseReach(free);bool changed=false;
  for(int r=0;r<N;r++)if(matched[r]>=0){
   int j=matched[r];U supported=back[j]&(toFree|reverseReach(bit(r)));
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
 auto a=avail(s);
 uint16_t tg[129][14]={};U possible_source[14]={};
 auto req=[&](int e,uint16_t guards)->bool{
  guards&=s.a[e];bool implied=false;for(int k=0;k<s.k[e];k++)if((s.cl[e][k]&guards)==s.cl[e][k])implied=true;
  if(!implied){if(!addcl(s,e,guards))return false;changed=true;wayclauses++;}return true;
 };
 for(int j=0;j<L;j++){
  int which=-1,count=0;
  for(int i=0;i<n;i++){int d=1<<i;
   U z[2]={domain[j]&a[2*i]&(domain[j+1]<<d),domain[j]&a[2*i+1]&(domain[j+1]>>d)};
   for(int sign=0;sign<2;sign++)if(z[sign]){
    int e=2*i+sign;which=e;count++;possible_source[e]|=z[sign];
    unsigned p=s.a[e];while(p){int k=__builtin_ctz(p);p&=p-1;if(z[sign]&T[k])tg[j][e]|=1u<<k;}
   }
  }
  if(!count)return -1;
  if(count==1&&!req(which,tg[j][which]))return -1;
 }
 // If the value of a bit is fixed at two times to opposite values,
 // some transition setting the later value must occur in that interval.
 // The union of available guards for that effect over the intervening
 // candidate edges is another necessary monotone OR clause.
 for(int i=0;i<n;i++){int last=0,sign=0;
  for(int j=1;j<=L;j++){
   int sgn=(domain[j]&T[2*i])?((domain[j]&T[2*i+1])?-1:0):1;
   if(sgn<0)continue;
   if(sgn!=sign){int e=2*i+sgn;uint16_t guards=0;for(int t=last;t<j;t++)guards|=tg[t][e];if(!req(e,guards))return -1;}
   last=j;sign=sgn;
  }
 }
 // A shortest-plan segment with d varying coordinates is itself a
 // shortest plan of a d-variable task (fix other guards appropriately).
 // At lengths M_d+1 every segment needs d+1 distinct changing bits.
 // Use the exact small maxima only when explicitly enabled; otherwise
 // use the universal 2^d-1 bound.
 int M[8]={0,1,3,7,15,31,63,127};if(allused){M[5]=29;M[6]=39;}
 int pc[129][14]={};
 for(int j=0;j<=L;j++)for(int p=0;p<2*n;p++)pc[j+1][p]=pc[j][p]+((domain[j]&~T[p])!=0);
 for(int d=1;d<n;d++){int len=M[d]+1;if(len>L)break;
  for(int l=0;l+len<=L;l++){int r=l+len;unsigned constant=0;
   for(int i=0;i<n;i++)if(pc[r+1][2*i]==pc[l][2*i]||pc[r+1][2*i+1]==pc[l][2*i+1])constant|=1u<<i;
   int varying=n-__builtin_popcount(constant);if(varying<=d){subcut++;return -1;}
   if(varying!=d+1)continue;
   for(int i=0;i<n;i++)if(!(constant>>i&1)){
    int need=0;if(!(domain[l]&T[2*i]))need|=1;else if(!(domain[l]&T[2*i+1]))need|=2;
    if(!(domain[r]&T[2*i]))need|=2;else if(!(domain[r]&T[2*i+1]))need|=1;
    for(int sign=0;sign<2;sign++)if(need>>sign&1){int e=2*i+sign;uint16_t guards=0;for(int j=l;j<r;j++)guards|=tg[j][e];long long old=wayclauses;if(!req(e,guards)){subcut++;return -1;}subclauses+=wayclauses-old;}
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
 if(stopped||interrupted||(limit&&nodes>=limit)){stopped=true;pending.push_back(s);return false;}nodes++;if(!propagate(s)){propcut++;return false;}if(nodes%1000000==0)cout<<"PROGRESS nodes "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" propdeleted "<<propdeleted<<" waydeleted "<<waydeleted<<" wayclauses "<<wayclauses<<" mindeleted "<<mindeleted<<" subclauses "<<subclauses<<" twocuts "<<twocuts<<" requirecuts "<<requirecuts<<" phases "<<phasecut<<"/"<<phasequeries<<" dag "<<dagcut<<"/"<<dagtight<<" catalog "<<cat4.hits<<"/"<<cat4.queries<<endl;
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
int main(int argc,char**argv){cat4.init("cube4-catalog-8.txt");
 n=atoi(argv[1]);L=atoi(argv[2]);N=1<<n;full=N==128?~U(0):(bit(N)-1);for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 INT[0]=full;for(int m=1;m<(1<<(2*n));m++){int p=__builtin_ctz(m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
 S s;if(string(argv[3])=="full"){for(int e=0;e<2*n;e++)s.a[e]=((1u<<(2*n))-1)&~(1u<<e);}else{ifstream f(argv[3]);int p,e;while(f>>p>>e)s.a[e]|=1u<<p;}
 auto start=chrono::steady_clock::now();vector<int>gs;for(int g=1;g<N;g++)if(__builtin_popcount(g)%2==L%2)gs.push_back(g);if(argc>4&&atoi(argv[4])>=0){gs.clear();gs.push_back(atoi(argv[4]));}if(argc>5)limit=atoll(argv[5]);allused=argc>6&&atoi(argv[6]);while(minreset<n&&((n-minreset+1)*(1<<minreset)-1)<L)minreset++;cout<<"minreset "<<minreset<<" allused "<<allused<<endl;
 int fullD[128];distances(avail(s),0,fullD);sort(gs.begin(),gs.end(),[&](int a,int b){return fullD[a]>fullD[b];});
 string ck=argc>7?argv[7]:"";if(!ck.empty()&&gs.size()!=1)abort();signal(SIGTERM,stop_signal);signal(SIGINT,stop_signal);signal(SIGUSR1,stop_signal);
 for(int g:gs){goal=g;long long old=nodes;vector<S>work={s};if(!ck.empty()&&ifstream(ck).good()){work=load_pending(ck,g);cout<<"Resumed "<<work.size()<<" states"<<endl;}
  for(int i=0;i<(int)work.size();i++){if(stopped)pending.push_back(work[i]);else if(dfs(work[i]))return 0;}
  cout<<"goal "<<g<<" nodes "<<nodes-old<<" total "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" propdeleted "<<propdeleted<<" waydeleted "<<waydeleted<<" wayclauses "<<wayclauses<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  if(stopped){if(!ck.empty()){save_pending(ck,pending);cout<<"CHECKPOINT "<<pending.size()<<" states saved"<<endl;}cout<<"UNKNOWN interrupted or node limit"<<endl;return 0;}
  if(!ck.empty())save_pending(ck,{});
 }
 cout<<"EXHAUSTED all template subsets for requested goals; nodes "<<nodes<<" max "<<best<<endl;
}
