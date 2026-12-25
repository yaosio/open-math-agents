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
U UNI[16384],INT[16384];uint16_t truth[128];int goal;U prescribed[129];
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
 // Construct the candidate layer domains; exact matching follows.
 U active=0,used=0;U layers[129]={},allowed_at[129]={};
 for(int j=0;j<=L;j++){
  active|=add_at[j];active&=~remove_at[j];allowed_at[j]=active&parity[j%2]&prescribed[j];
  // Prescribed masks need not be intervals; use exact matching below.
  if(!allowed_at[j])return false;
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
 if(stopped||interrupted||(limit&&nodes>=limit)){stopped=true;pending.push_back(s);return false;}nodes++;if(!propagate(s)){propcut++;return false;}if(nodes%1000000==0)cout<<"PROGRESS nodes "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" propdeleted "<<propdeleted<<" waydeleted "<<waydeleted<<" wayclauses "<<wayclauses<<" mindeleted "<<mindeleted<<" subclauses "<<subclauses<<" twocuts "<<twocuts<<" requirecuts "<<requirecuts<<endl;
 auto a=avail(s);int D[128];distances(a,0,D);int d=D[goal];if(d==255){unreachable++;return false;}if(d>best){best=d;if(best>=L-2)cout<<"BEST "<<best<<" goal "<<goal<<" nodes "<<nodes<<endl;}
 if(d>=L){output(node(s),goal,d);return true;}
 auto m=guaranteed(s);if(gd(m)<L){guaranteedcut++;return false;}U domains[129]={};if(!windowok(a,m,D,domains)){windowcut++;return false;}int wp=waypoint(s,m,domains);if(wp<0){waycut++;return false;}if(wp>0)return dfs(s);
 auto opts=support(s,a,m,D);if(opts.empty())abort();
 if(opts.size()>2){auto q=two_optional(s,a,m);if(!q.empty()){opts=move(q);twocuts++;}}
 for(auto op:opts){S trial=s;if(!addcl(trial,op.e,op.g)||gd(guaranteed(trial))<L){requirecuts++;if(!del(s,op.e,op.g))return false;return dfs(s);}}

 S parent=s;vector<pair<int,int>> H;vector<Move>live;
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

struct SeedDAG { int len,goal; U dag[129]={}; };
SeedDAG loadDAG(string path){
 S seed;ifstream f(path);int p,e;while(f>>p>>e)seed.a[e]|=1u<<p;if(!f.eof())abort();
 auto a=avail(seed);int F[128],R[128];SeedDAG z;z.len=distances(a,0,F);z.goal=0;while(z.goal<N&&F[z.goal]!=z.len)z.goal++;if(z.goal>=N||z.len<45||z.len>50)abort();distances(a,z.goal,R,true);for(int u=0;u<N;u++)if(F[u]+R[u]==z.len)z.dag[F[u]]|=bit(u);return z;
}
struct Chunk{int lo,hi,shift;};
struct Variant { vector<U>dom;vector<pair<int,int>>fixed;U occupied=0;int perm,tr;};
struct Part {S s;U occupied=0;vector<pair<int,int>>fixed;};
bool canbridge(U a,U b,int d){while(a){int u=first(a);a&=a-1;U q=b;while(q){int v=first(q);q&=q-1;if(__builtin_popcount((unsigned)(u^v))<=d)return true;}}return false;}
bool append(Part const&p,Variant const&v,Part&z){
 if(p.occupied&v.occupied)return false;z=p;z.occupied|=v.occupied;
 uint16_t bad[14]={};
 for(auto [j,u]:v.fixed){
  for(auto [i,w]:z.fixed)if(i+1<j){int d=w^u;if(__builtin_popcount((unsigned)d)==1){int b=__builtin_ctz((unsigned)d);bad[2*b+(u>>b&1)]|=truth[w];}}
  z.fixed.emplace_back(j,u);
 }
 for(int e=0;e<14;e++)if(bad[e]&z.s.a[e])if(!del(z.s,e,bad[e]))return false;
 for(int e=1;e<14;e+=2)if(!z.s.a[e])return false;
 // Consecutive singleton endpoints require their edge, even if the
 // singleton pair lies across adjacent chunks.
 for(int k=1;k<(int)z.fixed.size();k++){
  auto [i,u]=z.fixed[k-1];auto [j,v]=z.fixed[k];
  if(j!=i+1)continue;int d=u^v;if(__builtin_popcount((unsigned)d)!=1)return false;
  int b=__builtin_ctz((unsigned)d),e=2*b+(v>>b&1);if(!addcl(z.s,e,z.s.a[e]&truth[u]))return false;
 }
 return true;
}
// Partial anchored-geodesic propagation, without a designated goal.
// Combine all fixed anchors into forward and reverse upper envelopes.
// Any optional edge that would connect two guaranteed walks into a
// shorter path between two anchors must be disabled in every completion.
long long partialcuts=0,partialdeleted=0,partialqueries=0;
bool partial_propagate(Part&p){
 if(p.fixed.size()<3)return true;partialqueries++;
 while(true){
  auto m=guaranteed(p.s);int H[128],J[128];fill(H,H+N,10000);fill(J,J+N,10000);
  for(auto [t,u]:p.fixed){int F[128],R[128];distances(m,u,F);distances(m,u,R,true);
   for(int v=0;v<N;v++){if(F[v]<255)H[v]=min(H[v],t+F[v]);if(R[v]<255)J[v]=min(J[v],R[v]-t);}}
  for(auto [t,u]:p.fixed)if(H[u]<t||J[u]<-t){partialcuts++;return false;}
  uint16_t bad[14]={};
  for(int u=0;u<N;u++)if(H[u]<10000)for(int i=0;i<n;i++){
   int v=u^(1<<i),e=2*i+(v>>i&1);if(H[u]+1+J[v]<0)bad[e]|=truth[u];
  }
  bool change=false;for(int e=0;e<14;e++)if(bad[e]&p.s.a[e]){partialdeleted+=__builtin_popcount(bad[e]&p.s.a[e]);change=true;if(!del(p.s,e,bad[e])){partialcuts++;return false;}}
  if(!change)break;
 }
 auto a=avail(p.s);
 for(int k=1;k<(int)p.fixed.size();k++){
  auto [i,u]=p.fixed[k-1];auto [j,v]=p.fixed[k];if(j==i+1)continue;
  int D[128];distances(a,u,D);if(D[v]>j-i){partialcuts++;return false;}
 }
 return true;
}
int main(int argc,char**argv){
 n=7;N=128;L=51;full=~U(0);allused=true;minreset=4;
 int count=atoi(argv[2]),mode=atoi(argv[3]);limit=atoll(argv[4]);long long globalcap=atoll(argv[5]);
 for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}for(int e=0;e<14;e++)OLD[e]=T[e^1];INT[0]=full;for(int m=1;m<(1<<14);m++){int p=__builtin_ctz(m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
 auto A=loadDAG(argv[1]);if(A.len!=50)abort();
 vector<Chunk>C;if(count==3)C={{0,15,0},{18,32,0},{35,50,1}};else if(count==4)C={{0,10,0},{13,23,0},{26,36,0},{39,50,1}};else if(count==5)C={{0,8,0},{11,18,0},{21,28,0},{31,38,0},{41,50,1}};else abort();
 vector<array<int,7>> P;array<int,7> p;iota(p.begin(),p.end(),0);P.push_back(p);
 if(mode==1){for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){auto q=p;swap(q[i],q[j]);P.push_back(q);}}
 if(mode==2)while(next_permutation(p.begin(),p.end()))P.push_back(p);
 vector<vector<Variant>>V(count);
 for(int k=0;k<count;k++){
  auto c=C[k];unordered_set<string>seen;
  for(int pid=0;pid<(k?int(P.size()):1);pid++){
   int mp[128]={};for(int u=0;u<N;u++)for(int i=0;i<n;i++)if(u>>i&1)mp[u]|=1<<P[pid][i];
   for(int tr=0;tr<(k?N:1);tr++)if(__builtin_popcount((unsigned)tr)%2==c.shift){
    Variant v;v.perm=pid;v.tr=tr;string key;
    for(int j=c.lo;j<=c.hi;j++){U q=A.dag[j],r=0;while(q){int u=first(q);q&=q-1;r|=bit(mp[u]^tr);}v.dom.push_back(r);key.append((char*)&r,sizeof(r));if(pop(r)==1){int u=first(r);v.fixed.emplace_back(j+c.shift,u);v.occupied|=r;}}
    if(seen.insert(key).second)V[k].push_back(move(v));
   }
  }
  sort(V[k].begin(),V[k].end(),[](Variant const&a,Variant const&b){return tuple(__builtin_popcount((unsigned)a.tr),a.perm,a.tr)<tuple(__builtin_popcount((unsigned)b.tr),b.perm,b.tr);});cout<<"chunk "<<k<<" range "<<c.lo<<":"<<c.hi<<" shift "<<c.shift<<" distinct transforms "<<V[k].size()<<endl;
 }
 for(int j=0;j<=L;j++)prescribed[j]=full;
 Part root;for(int e=0;e<14;e++)root.s.a[e]=((1u<<14)-1)&~(1u<<e);for(int e=1;e<14;e+=2)addcl(root.s,e,root.s.a[e]);
 long long attempts[8]={},reachcuts[8]={},clcuts[8]={},accepted[8]={},families=0,total=0,unresolved=0,allattempts=0;bool globalstop=false;auto start=chrono::steady_clock::now();vector<int>selected(count);
 auto recurse=[&](auto&&self,int k,Part const&s,U previous)->bool{
  if(k==count){
   families++;goal=first(prescribed[L]);
   nodes=0;stopped=false;interrupted=0;pending.clear();best=0;
   if(dfs(s.s)){cout<<"FOUND chunk splice";for(int i=0;i<count;i++)cout<<" ["<<V[i][selected[i]].perm<<","<<V[i][selected[i]].tr<<"]";cout<<endl;return true;}
   total+=nodes;unresolved+=stopped;return false;
  }
  auto c=C[k];int gap=k?c.lo+c.shift-(C[k-1].hi+C[k-1].shift):0;
  for(int i=0;i<(int)V[k].size();i++){
   if(globalcap&&allattempts>=globalcap){globalstop=true;return false;}
   allattempts++;attempts[k]++;
   auto&v=V[k][i];if(k&&!canbridge(previous,v.dom.front(),gap)){reachcuts[k]++;continue;}
   Part z;if(!append(s,v,z)){clcuts[k]++;continue;}if(k+1<count&&!partial_propagate(z))continue;
   accepted[k]++;selected[k]=i;
   for(int j=0;j<(int)v.dom.size();j++)prescribed[c.lo+c.shift+j]=v.dom[j];
   if(self(self,k+1,z,v.dom.back()))return true;
   if(globalstop)return false;
  }
  for(int j=c.lo+c.shift;j<=c.hi+c.shift;j++)prescribed[j]=full;
  return false;
 };
 if(recurse(recurse,0,root,0))return 0;
 for(int k=0;k<count;k++)cout<<"depth "<<k<<" attempts "<<attempts[k]<<" bridgecut "<<reachcuts[k]<<" clausecut "<<clcuts[k]<<" survive "<<accepted[k]<<endl;
 cout<<(globalstop?"UNKNOWN global cap":"DONE")<<" families "<<families<<" nodes "<<total<<" unresolved "<<unresolved<<" attempts "<<allattempts<<" partial queries "<<partialqueries<<" cuts "<<partialcuts<<" guards "<<partialdeleted<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
