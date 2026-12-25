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
U UNI[16384],INT[16384];uint16_t truth[128];int goal;uint16_t guide[14]={};bool guided=false;
long long nodes=0,unreachable=0,guaranteedcut=0,forced=0,invalid=0;int best=0;long long windowcut=0,layercut=0,matchcut=0,propdeleted=0,propcut=0,waydeleted=0,wayclauses=0,waycut=0;long long limit=0;bool stopped=false,allused=false;volatile sig_atomic_t interrupted=0;vector<S> pending;int minreset=0;
Mask avail(S const&s){Mask m{};for(int e=0;e<2*n;e++)m[e]=UNI[s.a[e]]&OLD[e];return m;}
Mask guaranteed(S const&s){Mask m{};for(int e=0;e<2*n;e++){for(int j=0;j<s.k[e];j++)m[e]|=INT[s.cl[e][j]];m[e]&=OLD[e];}return m;}
int gd(Mask const&m){U fr=1,seen=1;int d=0;while(fr){if(fr&bit(goal))return d;fr=step(fr,m)&~seen;seen|=fr;d++;}return 255;}
bool addcl(S&s,int e,uint16_t mask){mask&=s.a[e];if(!mask)return false;for(int j=0;j<s.k[e];j++)if((s.cl[e][j]&mask)==s.cl[e][j])return true;int k=0;for(int j=0;j<s.k[e];j++)if((s.cl[e][j]&mask)!=mask)s.cl[e][k++]=s.cl[e][j];if(k>=64)abort();s.cl[e][k]=mask;s.k[e]=k+1;return true;}
bool del(S&s,int e,uint16_t mask){s.a[e]&=~mask;uint16_t old[64];int k=s.k[e];copy(s.cl[e],s.cl[e]+k,old);s.k[e]=0;for(int j=0;j<k;j++)if(!addcl(s,e,old[j]))return false;return true;}

// Canonical row feasibility: non-tautological masks choose at most
// one literal per other variable, represented by an assignment of 128
// possible sign choices. Unconditional is a separate singleton.
long long canonicalDeleted=0,canonicalCut=0,crossCuts=0,crossUnits=0;uint16_t outreq[14]{};vector<array<pair<uint8_t,uint8_t>,3>> multireq;long long multiunits=0,multicuts=0;
bool canonical(S&s){
 for(int e=0;e<2*n;e++)if(s.k[e]){
  unsigned u=1u<<(e^1),a=s.a[e],other=a&~u;bool un=bool(a&u);U sign=full;
  for(int j=0;j<s.k[e];j++){unsigned c=s.cl[e][j];un&=bool(c&u);sign&=UNI[c&~u];}
  unsigned keep=un?u:0;
  for(unsigned q=other;q;q&=q-1){int p=__builtin_ctz(q);if(sign&T[p])keep|=1u<<p;}
  if(!keep){canonicalCut++;return false;}
  if(a&~keep){canonicalDeleted+=__builtin_popcount(a&~keep);if(!del(s,e,a&~keep)){canonicalCut++;return false;}}
 }
 return true;
}


int crossprop(S&s){int changed=0;for(int p=0;p<14;p++)if(outreq[p]){
 unsigned m=0;for(int e=0;e<14;e++)if((outreq[p]>>e&1)&&(s.a[e]>>p&1))m|=1u<<e;
 if(!m){crossCuts++;return -1;}
 if(!(m&(m-1))){int e=__builtin_ctz(m);bool have=false;for(int j=0;j<s.k[e];j++)have|=s.cl[e][j]==(1u<<p);if(!have){if(!addcl(s,e,1u<<p)){crossCuts++;return -1;}crossUnits++;changed=1;}}
 }
 for(auto const&C:multireq){int effect=-1;unsigned mask=0;bool mixed=false;
  for(auto[p,e]:C)if(e<14&&(s.a[e]>>p&1)){if(effect<0)effect=e;else if(effect!=e)mixed=true;mask|=1u<<p;}
  if(effect<0){multicuts++;return -1;}
  if(!mixed){bool have=false;for(int j=0;j<s.k[effect];j++)have|=(s.cl[effect][j]&mask)==s.cl[effect][j];if(!have){if(!addcl(s,effect,mask)){multicuts++;return -1;}multiunits++;changed=1;}}
 }
 return changed;}


long long freeBitCut=0,freeBitDel=0;
int independentbit(S&s){
 for(int i=0;i<7;i++)for(int b=0;b<2;b++){int e=2*i+b,p=e^1;bool mandatory=false;for(int k=0;k<s.k[e];k++)mandatory|=s.cl[e][k]==(1u<<p);
  if(mandatory&&(s.a[p]>>e&1)){if(!del(s,p,1u<<e)){freeBitCut++;return -1;}freeBitDel++;return 1;}
 }
 return 0;
}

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
bool windowok(Mask const&a,Mask const&m,int const*F,U*domains){
 int R[128],H[128],J[128];distances(a,goal,R,true);
 // Cheap parity capacity of available start->goal corridor.
 int same=0,opp=0;
 for(int u=0;u<N;u++)if(F[u]!=255&&R[u]!=255){if(__builtin_popcount(u)%2)opp++;else same++;}
 if(min(2*same-1,2*opp)<L)return false;
 distances(m,0,H);distances(m,goal,J,true);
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
  if(!canonical(s))return false;int fr=independentbit(s);if(fr<0)return false;if(fr>0)continue;int cr=crossprop(s);if(cr<0)return false;if(cr>0)continue;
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

int waypoint(S&s,Mask const&m,U const*domain){
 int H[128],J[128];distances(m,0,H);distances(m,goal,J,true);
 vector<pair<int,int>>fixed;
 // A layer need not be a singleton. Its true vertex is some member
 // of the domain. A guaranteed path from EVERY member to v gives a
 // valid upper distance to v, using the worst member's distance.
 int FF[128][128],RR[128][128];bool cached[128]={};
 for(int j=1;j<L;j++)if(pop(domain[j])<=3){int maxF[128]={},maxR[128]={};U q=domain[j];if(!q)return -1;if(pop(q)==1)fixed.push_back({first(q),j});
  while(q){int u=first(q);q&=q-1;if(!cached[u]){distances(m,u,FF[u]);distances(m,u,RR[u],true);cached[u]=true;}
   for(int v=0;v<N;v++){maxF[v]=max(maxF[v],FF[u][v]);maxR[v]=max(maxR[v],RR[u][v]);}}
  for(int v=0;v<N;v++){H[v]=min(H[v],j+maxF[v]);J[v]=min(J[v],L-j+maxR[v]);}
 }
 if(H[goal]<L||J[0]<L)return -1;
 for(auto[u,j]:fixed)if(H[u]<j||J[u]<L-j)return -1;
 bool changed=false;
 uint16_t bad[14]={};
 for(int u=0;u<N;u++)if(H[u]<255)for(int i=0;i<n;i++){int v=u^(1<<i),e=2*i+(v>>i&1);if(H[u]+1+J[v]<L)bad[e]|=truth[u];}
 for(int e=0;e<2*n;e++)if(bad[e]&s.a[e]){changed=true;waydeleted+=__builtin_popcount(bad[e]&s.a[e]);if(!del(s,e,bad[e]))return -1;}
 // Every layer-to-layer transition must use one edge. If all remaining
 // choices have the same effect, their union of guards is a required OR.
 auto a=avail(s);
 for(int j=0;j<L;j++){
  int which=-1;uint16_t guards=0;
  for(int i=0;i<n;i++){int d=1<<i;
   U sources=domain[j]&a[2*i]& (domain[j+1]<<d);
   if(sources){if(which>=0&&which!=2*i){which=-2;break;}which=2*i;while(sources){int u=first(sources);sources&=sources-1;guards|=truth[u];}}
   sources=domain[j]&a[2*i+1]& (domain[j+1]>>d);
   if(sources){if(which>=0&&which!=2*i+1){which=-2;break;}which=2*i+1;while(sources){int u=first(sources);sources&=sources-1;guards|=truth[u];}}
  }
  if(which==-1)return -1;
  if(which>=0){guards&=s.a[which];bool implied=false;for(int k=0;k<s.k[which];k++)if((s.cl[which][k]&guards)==s.cl[which][k])implied=true;if(!implied){if(!addcl(s,which,guards))return -1;changed=true;wayclauses++;}}
 }
 return changed?1:0;
}

long long equiv50=0;string known50;
array<uint16_t,14> normalize(array<uint16_t,14>a){
 for(int e=0;e<2*n;e++){bool unconditional=a[e]>>(e^1)&1;for(int i=0;i<n;i++)if((a[e]>>(2*i)&3)==3)unconditional=true;if(unconditional)a[e]=1u<<(e^1);}return a;
}
array<uint16_t,14> reverse_goal(array<uint16_t,14>const&a){
 array<uint16_t,14>b{};auto ren=[&](int p){return p^((goal>>(p/2))&1);};
 for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(a[e]>>p&1){int q=p;if(p/2==e/2)q^=1;b[ren(e^1)]|=1u<<ren(q);}return normalize(b);
}
string canon50(array<uint16_t,14>a){
 a=normalize(a);string best;
 for(int rev=0;rev<2;rev++){auto b=rev?reverse_goal(a):a;vector<int>p(n);iota(p.begin(),p.end(),0);
  do{bool match=true;for(int i=0;i<n;i++)if((goal>>i&1)!=(goal>>p[i]&1)){match=false;break;}if(!match)continue;
   array<uint16_t,14>c{};for(int e=0;e<2*n;e++)for(int q=0;q<2*n;q++)if(b[e]>>q&1)c[2*p[e/2]+e%2]|=1u<<(2*p[q/2]+q%2);
   string z;for(int e=0;e<2*n;e++){z.push_back(c[e]&255);z.push_back(c[e]>>8);}if(best.empty()||z<best)best=move(z);
  }while(next_permutation(p.begin(),p.end()));
 }
 return best;
}
bool dfs(S const&);
bool nearleaf(S const&s,int d){assert(d>=L);output(node(s),goal,d);return true;}

// DAG order + known endpoints: exact balance c_terminal - c_other
// equals Hamming change (0 or1), not just an upper inequality.
// Every candidate subgraph's causal chains increase in the fixed order.
int dagPos[14],dagLit[14],dagMate[14],dagTerm,dagLambda[7];bool dagFirst;
long long dagCapCuts=0,dagDualCuts=0,dagTests=0;
bool dagcausal(S const&s){
 dagTests++;int par[14]{},reach[14]{},cap[14]{},vc[7]{};
 for(int j=0;j<14;j++){int e=dagLit[j];unsigned a=s.a[e]&~(1u<<(e^1));while(a){int p=__builtin_ctz(a);a&=a-1;int k=dagPos[p];assert(k<j);par[j]|=1<<k;}}
 for(int i=13;i>=0;i--){reach[i]=1<<i;for(int j=i+1;j<14;j++)if(par[j]>>i&1)reach[i]|=reach[j];cap[i]=s.a[dagLit[i]]?__builtin_popcount((unsigned)(reach[i]&dagTerm)):0;}
 int total=0;
 for(int i=0;i<14;i++)if(i<dagMate[i]){
  int j=dagMate[i],t=(dagTerm>>i&1)?i:j,u=t==i?j:i,v=dagLit[i]/2,delta=goal>>v&1;
  int x=min(cap[u],cap[t]-delta);if(x<1-delta){dagCapCuts++;return true;}
  int sum=2*x+delta;
  if(!(reach[i]>>j&1)){int q=__builtin_popcount((unsigned)((reach[i]|reach[j])&dagTerm));if((q&1)!=delta)q--;sum=min(sum,q);}
  if(sum<2-delta){dagCapCuts++;return true;}vc[v]=sum;total+=sum;
 }
 if(total<L){dagCapCuts++;return true;}
 sort(vc,vc+7);constexpr int M[8]={0,1,3,7,15,29,39,127};int B=0;for(int k=1;k<=7;k++){B+=vc[k-1];if((B+1)*M[7-k]+B<L){dagCapCuts++;return true;}}
 auto dual=[&](int*lam){int d[14]{},ans=0;for(int j=0;j<14;j++)if(cap[j]){
  int b=0,p=par[j];while(p){int i=__builtin_ctz((unsigned)p);p&=p-1;if(cap[i])b=max(b,d[i]);}
  d[j]=b+4+((dagTerm>>j&1)?-lam[dagLit[j]/2]:lam[dagLit[j]/2]);if(dagTerm>>j&1)ans+=d[j];
 }for(int j=0;j<7;j++)if(goal>>j&1)ans+=lam[j];return ans;};
 if(dagFirst){dagFirst=false;fill(dagLambda,dagLambda+7,0);int z=dual(dagLambda);if(z<4*L){dagDualCuts++;return true;}
  for(int k=0;k<2;k++){int prev=z;for(int j=0;j<7;j++){int best=dagLambda[j];for(int q=-8;q<=8;q++){dagLambda[j]=q;int u=dual(dagLambda);if(u<z){z=u;best=q;}}dagLambda[j]=best;if(z<4*L){dagDualCuts++;return true;}}if(z==prev)break;}
 }else if(dual(dagLambda)<4*L){dagDualCuts++;return true;}
 return false;
}

bool dfs(S const&input){
 S s=input;if(allused){for(int i=0;i<n;i++)if(!addcl(s,2*i+1,s.a[2*i+1])||(!(goal>>i&1)&&!addcl(s,2*i,s.a[2*i])))return false;}
 int reset=0;for(int i=0;i<n;i++)reset+=s.a[2*i]!=0;if(reset<minreset)return false;if(reset==minreset)for(int i=0;i<n;i++)if(s.a[2*i]&&!addcl(s,2*i,s.a[2*i]))return false;
 if(stopped||interrupted||(limit&&nodes>=limit)){stopped=true;pending.push_back(s);return false;}nodes++;if(!propagate(s)){propcut++;return false;}if(dagcausal(s))return false;if(nodes%1000000==0)cout<<"PROGRESS nodes "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" propdeleted "<<propdeleted<<" waydeleted "<<waydeleted<<" wayclauses "<<wayclauses<<endl;
 auto a=avail(s);int D[128];distances(a,0,D);int d=D[goal];if(d==255){unreachable++;return false;}if(d>best){best=d;if(best>=L-2)cout<<"BEST "<<best<<" goal "<<goal<<" nodes "<<nodes<<endl;}
 if(d>=L)return nearleaf(s,d);
 auto m=guaranteed(s);if(gd(m)<L){guaranteedcut++;return false;}U domains[129]={};if(!windowok(a,m,D,domains)){windowcut++;return false;}int wp=waypoint(s,m,domains);if(wp<0){waycut++;return false;}if(wp>0)return dfs(s);
 auto opts=support(s,a,m,D);if(opts.empty())abort();
 S parent=s;vector<pair<int,int>>H;vector<Move>live;
 for(auto op:opts){S child=parent;if(!del(child,op.e,op.g)||gd(avail(child))==255){forced++;if(!require_orbit(parent,op.e,op.g,H)){invalid++;return false;}continue;}
  int nd=gd(avail(child));if(nd>=L){op.score=nd*32+__builtin_popcount(op.g);live.push_back(op);continue;}
  op.score=nd*32+__builtin_popcount(op.g)-(guided?1024*__builtin_popcount(op.g&guide[op.e]):0);live.push_back(op);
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


using A=array<int,14>;
struct AH{size_t operator()(A const&a)const{size_t h=0;for(int x:a)h=h*17+x+1;return h;}};
struct Move2{int dest=-1;array<uint8_t,14>p{};array<uint8_t,7>sv{},flip{};};
struct Combo{Move2 m;array<pair<uint8_t,uint8_t>,3>inv;};struct Ord{A mate,v;vector<Move2>moves,rightmoves;vector<Combo>combos;};
uint32_t transformTerm(Move2 const&m,int z){unsigned r=0;while(z){int j=__builtin_ctz((unsigned)z);z&=z-1;r|=1<<m.p[j];}return r;}
uint32_t transformStart(Move2 const&m,int s){unsigned r=0;for(int j=0;j<7;j++)r|=(((s>>j&1)^m.flip[j])<<m.sv[j]);return r;}
uint64_t key2(int i,int z,int s){return (uint64_t(i)<<21)|(uint64_t(z)<<7)|s;}
int main(int argc,char**argv){
 n=7;N=128;L=51;full=~U(0);for(int u=0;u<N;u++)for(int p=0;p<14;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}for(int e=0;e<14;e++)OLD[e]=T[e^1];
 INT[0]=full;for(int m=1;m<(1<<14);m++){int p=__builtin_ctz(m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
 allused=true;while(minreset<n&&((n-minreset+1)*(1<<minreset)-1)<L)minreset++;
 ifstream f(argv[1]);vector<Ord>V;unordered_map<A,int,AH>index;A a;int k,z;
 while(f>>a[0]){for(int j=1;j<14;j++)f>>a[j];f>>k;while(k--)f>>z;Ord o;o.mate=a;int at=0;for(int j=0;j<14;j++)if(j<a[j]){o.v[j]=2*at;o.v[a[j]]=2*at+1;at++;}index[a]=V.size();V.push_back(o);}
 auto prepare=[&](Ord&o){
  // j,k triangular, j>=1, k<j. Permute positions; recanonicalize
  // complementary variable numbering (first occurrence sign 0).
  for(int j=1;j<14;j++)for(int k=0;k<j;k++){
   Move2 m;for(int i=0;i<14;i++)m.p[i]=i;m.p[j]=k;for(int i=k;i<j;i++)m.p[i]=i+1;
   A q;for(int i=0;i<14;i++)q[m.p[i]]=m.p[o.mate[i]];
   auto it=index.find(q);if(it!=index.end()){
    m.dest=it->second;auto&v=V[m.dest].v;
    for(int i=0;i<14;i++)if(!(o.v[i]&1)){int old=o.v[i]/2,newp=v[m.p[i]];m.sv[old]=newp/2;m.flip[old]=newp&1;}
   }o.moves.push_back(m);
  }

  for(int j=0;j<13;j++)for(int k=j+1;k<14;k++){
   Move2 m;for(int i=0;i<14;i++)m.p[i]=i;m.p[j]=k;for(int i=j+1;i<=k;i++)m.p[i]=i-1;
   A q;for(int i=0;i<14;i++)q[m.p[i]]=m.p[o.mate[i]];
   auto it=index.find(q);if(it!=index.end()){
    m.dest=it->second;auto&v=V[m.dest].v;
    for(int i=0;i<14;i++)if(!(o.v[i]&1)){int old=o.v[i]/2,newp=v[m.p[i]];m.sv[old]=newp/2;m.flip[old]=newp&1;}
   }o.rightmoves.push_back(m);
  }

  auto combo=[&](Move2 m,array<pair<uint8_t,uint8_t>,3>inv){
   A q;for(int i=0;i<14;i++)q[m.p[i]]=m.p[o.mate[i]];
   auto it=index.find(q);if(it!=index.end()){m.dest=it->second;auto&v=V[m.dest].v;for(int i=0;i<14;i++)if(!(o.v[i]&1)){int old=o.v[i]/2,newp=v[m.p[i]];m.sv[old]=newp/2;m.flip[old]=newp&1;}}
   o.combos.push_back({m,inv});
  };
  for(int j=0;j<13;j++)for(int k=j+2;k<13;k++){
   Move2 m;for(int i=0;i<14;i++)m.p[i]=i;swap(m.p[j],m.p[j+1]);swap(m.p[k],m.p[k+1]);
   combo(m,{{{(uint8_t)j,(uint8_t)(j+1)},{(uint8_t)k,(uint8_t)(k+1)},{0,255}}});
  }
  for(int j=0;j<12;j++){
   Move2 m;for(int i=0;i<14;i++)m.p[i]=i;swap(m.p[j],m.p[j+2]);
   combo(m,{{{(uint8_t)j,(uint8_t)(j+1)},{(uint8_t)j,(uint8_t)(j+2)},{(uint8_t)(j+1),(uint8_t)(j+2)}}});
  }
 };
 ifstream in(argv[2]);vector<array<int,3>>pairs;vector<unordered_map<int,U>>alive(V.size());int i,s;
 while(in>>i>>z>>s){U&b=alive[i][z];assert(!(b&bit(s)));b|=bit(s);pairs.push_back({i,z,s});}
 auto contains=[&](int i,int z,int s){if(i<0)return false;auto it=alive[i].find(z);return it!=alive[i].end()&&bool(it->second&bit(s));};
 int begin=atoi(argv[3]),end=min((int)pairs.size(),atoi(argv[4])),cap=atoi(argv[5]);ofstream out(argv[6]);auto t=chrono::steady_clock::now();long long cnt=0,exact=0,unknown=0,forcedEdges=0;int last=-1;
 for(int q=begin;q<end;q++){
  auto[i,term,start]=pairs[q];auto&o=V[i];if(i!=last){if(last>=0){V[last].moves.clear();V[last].rightmoves.clear();V[last].combos.clear();}prepare(o);last=i;}A threshold;for(int j=0;j<14;j++)threshold[j]=-1;
  for(int j=1;j<14;j++)for(int k=j-1;k>=0;k--){
   auto&m=o.moves[j*(j-1)/2+k];
   if(m.dest<0||!contains(m.dest,transformTerm(m,term),transformStart(m,start))){threshold[j]=max(threshold[j],k);forcedEdges+=k==j-1;break;}
  }
  int finish=0;for(int j=0;j<14;j++)if((term>>j&1)&&(o.v[j]&1))finish|=1<<(o.v[j]/2);
  goal=start^finish;assert(__builtin_popcount((unsigned)goal)&1);cnt++;
  A p;for(int j=0;j<14;j++)p[j]=o.v[j]^(start>>(o.v[j]/2)&1);
  bool impossible=false;fill(outreq,outreq+14,0);
  for(int j=0;j<13;j++)for(int k=j+1;k<14;k++){
   int idx=j*13-j*(j-1)/2+(k-j-1);
   auto&m=o.rightmoves[idx];
   if(m.dest<0||!contains(m.dest,transformTerm(m,term),transformStart(m,start))){for(int h=j+1;h<=k;h++)if(h!=o.mate[j])outreq[p[j]]|=1u<<p[h];if(!outreq[p[j]])impossible=true;break;}
  }
  multireq.clear();
  for(auto&c:o.combos){auto&m=c.m;if(m.dest>=0&&contains(m.dest,transformTerm(m,term),transformStart(m,start)))continue;
   bool redundant=false;array<pair<uint8_t,uint8_t>,3>C{};
   for(int k=0;k<3;k++){auto[u,v]=c.inv[k];if(v==255||o.mate[u]==v){C[k]={0,255};continue;}
    if((u==v-1&&threshold[v]==u)||outreq[p[u]]==(1u<<p[v]))redundant=true;
    C[k]={uint8_t(p[u]),uint8_t(p[v])};
   }if(!redundant){if(all_of(C.begin(),C.end(),[](auto q){return q.second==255;}))impossible=true;else multireq.push_back(C);}
  }
  dagFirst=true;dagTerm=term;for(int j=0;j<14;j++){dagPos[p[j]]=j;dagLit[j]=p[j];dagMate[j]=o.mate[j];}
  S st;for(int j=0;j<14;j++){st.a[p[j]]|=1u<<(p[j]^1);for(int h=0;h<j;h++)if(h!=o.mate[j])st.a[p[j]]|=1u<<p[h];}
  bool valid=!impossible;for(int j=0;j<14;j++)if(threshold[j]>=0){unsigned mask=0;for(int h=threshold[j];h<j;h++)if(h!=o.mate[j])mask|=1<<p[h];if(!addcl(st,p[j],mask)){valid=false;break;}}
  if(!valid){exact++;continue;}
  limit=nodes+cap;stopped=false;pending.clear();if(dfs(st)){cout<<"POSITIVE "<<i<<" term "<<term<<" start "<<start<<endl;return 0;}
  if(stopped){unknown++;out<<i<<" "<<term<<" "<<start<<"\n";}else exact++;
  if((q-begin+1)%10000==0)cout<<"PROGRESS "<<q+1<<" pairs "<<cnt<<" exact "<<exact<<" unknown "<<unknown<<" nodes "<<nodes<<" forced "<<forcedEdges<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"DONE "<<begin<<" "<<end<<" pairs "<<cnt<<" exact "<<exact<<" unknown "<<unknown<<" nodes "<<nodes<<" forced "<<forcedEdges<<" canonicaldels "<<canonicalDeleted<<" canonicalcuts "<<canonicalCut<<" crosscuts "<<crossCuts<<" crossunits "<<crossUnits<<" multiunits "<<multiunits<<" multicuts "<<multicuts<<" dagcap "<<dagCapCuts<<" dagdual "<<dagDualCuts<<" dagtests "<<dagTests<<" freebitcuts "<<freeBitCut<<" freebitdels "<<freeBitDel<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
