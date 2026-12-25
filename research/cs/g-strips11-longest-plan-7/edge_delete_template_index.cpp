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

vector<vector<uint64_t>> templateIndex;vector<int>checkOrder;int nt=0,words=0,maxTemplate=0;long long templatecut=0,templatequery=0;
void initTemplates(vector<string>files){
 if(n!=7||L!=51)abort();set<array<uint16_t,14>>all;
 for(auto&f:files){
  array<uint16_t,14>A{};ifstream in(f);int p,e;while(in>>p>>e)A[e]|=1u<<p;vector<int>perm(n);iota(perm.begin(),perm.end(),0);
  do{array<uint16_t,14>B{};for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(A[e]>>p&1)B[2*perm[e/2]+e%2]|=1u<<(2*perm[p/2]+p%2);all.insert(B);}while(next_permutation(perm.begin(),perm.end()));
 }
 nt=all.size();words=(nt+63)/64;templateIndex.assign(2*n*2*n,vector<uint64_t>(words));int j=0,frequency[196]={};
 for(auto&A:all){int c=0;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(A[e]>>p&1){int k=e*2*n+p;templateIndex[k][j/64]|=1ULL<<(j%64);frequency[k]++;c++;}maxTemplate=max(maxTemplate,c);j++;}
 checkOrder.resize(2*n*2*n);iota(checkOrder.begin(),checkOrder.end(),0);sort(checkOrder.begin(),checkOrder.end(),[&](int a,int b){return frequency[a]<frequency[b];});
 cout<<"Loaded "<<nt<<" distinct certified template relabelings, max rules "<<maxTemplate<<endl;
}
bool templateExcluded(S const&s){
 if(!nt)return false;int c=0;for(int e=0;e<2*n;e++)c+=__builtin_popcount(s.a[e]);if(c>maxTemplate)return false;
 templatequery++;uint64_t live[200]={};if(words>200)abort();fill(live,live+words,~0ULL);
 for(int k:checkOrder)if(s.a[k/(2*n)]>>(k%(2*n))&1){uint64_t any=0;for(int j=0;j<words;j++){live[j]&=templateIndex[k][j];any|=live[j];}if(!any)return false;}
 return true;
}
bool dfs(S const&input){
 S s=input;if(templateExcluded(s)){templatecut++;return false;}if(allused){for(int i=0;i<n;i++)if(!addcl(s,2*i+1,s.a[2*i+1])||(!(goal>>i&1)&&!addcl(s,2*i,s.a[2*i])))return false;}
 int reset=0;for(int i=0;i<n;i++)reset+=s.a[2*i]!=0;if(reset<minreset)return false;if(reset==minreset)for(int i=0;i<n;i++)if(s.a[2*i]&&!addcl(s,2*i,s.a[2*i]))return false;
 if(stopped||interrupted||(limit&&nodes>=limit)){stopped=true;pending.push_back(s);return false;}nodes++;if(!propagate(s)){propcut++;return false;}if(nodes%1000000==0)cout<<"PROGRESS nodes "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" propdeleted "<<propdeleted<<" waydeleted "<<waydeleted<<" wayclauses "<<wayclauses<<" templatecut "<<templatecut<<"/"<<templatequery<<endl;
 auto a=avail(s);int D[128];distances(a,0,D);int d=D[goal];if(d==255){unreachable++;return false;}if(d>best){best=d;if(best>=L-2)cout<<"BEST "<<best<<" goal "<<goal<<" nodes "<<nodes<<endl;}
 if(d>=L){output(node(s),goal,d);return true;}
 auto m=guaranteed(s);if(gd(m)<L){guaranteedcut++;return false;}U domains[129]={};if(!windowok(a,m,D,domains)){windowcut++;return false;}int wp=waypoint(s,m,domains);if(wp<0){waycut++;return false;}if(wp>0)return dfs(s);
 auto opts=support(s,a,m,D);if(opts.empty())abort();
 S parent=s;auto H=autos(s);vector<Move>live;
 for(auto op:opts){S child=parent;if(!del(child,op.e,op.g)||gd(avail(child))==255){forced++;if(!require_orbit(parent,op.e,op.g,H)){invalid++;return false;}continue;}
  int nd=gd(avail(child));if(nd>=L){output(node(child),goal,nd);return true;}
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
int main(int argc,char**argv){
 n=atoi(argv[1]);L=atoi(argv[2]);N=1<<n;full=N==128?~U(0):(bit(N)-1);for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 INT[0]=full;for(int m=1;m<(1<<(2*n));m++){int p=__builtin_ctz(m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
 S s;if(string(argv[3])=="full"){for(int e=0;e<2*n;e++)s.a[e]=((1u<<(2*n))-1)&~(1u<<e);}else{ifstream f(argv[3]);int p,e;while(f>>p>>e)s.a[e]|=1u<<p;}
 auto start=chrono::steady_clock::now();vector<int>gs;for(int g=1;g<N;g++)if(__builtin_popcount(g)%2==L%2)gs.push_back(g);if(argc>4&&atoi(argv[4])>=0){gs.clear();gs.push_back(atoi(argv[4]));}if(argc>5)limit=atoll(argv[5]);allused=argc>6&&atoi(argv[6]);while(minreset<n&&((n-minreset+1)*(1<<minreset)-1)<L)minreset++;cout<<"minreset "<<minreset<<" allused "<<allused<<endl;
 int fullD[128];distances(avail(s),0,fullD);sort(gs.begin(),gs.end(),[&](int a,int b){return fullD[a]>fullD[b];});
 if(argc>8){ifstream f(argv[8]);int p,e;while(f>>p>>e){guide[e]|=1u<<p;guided=true;}}if(argc>9){vector<string>files;for(int j=9;j<argc;j++)files.push_back(argv[j]);initTemplates(files);}string ck=argc>7?argv[7]:"";if(!ck.empty()&&gs.size()!=1)abort();signal(SIGTERM,stop_signal);signal(SIGINT,stop_signal);signal(SIGUSR1,stop_signal);
 for(int g:gs){goal=g;long long old=nodes;vector<S>work={s};if(!ck.empty()&&ifstream(ck).good()){work=load_pending(ck,g);cout<<"Resumed "<<work.size()<<" states"<<endl;}
  for(int i=0;i<(int)work.size();i++){if(stopped)pending.push_back(work[i]);else if(dfs(work[i]))return 0;}
  cout<<"goal "<<g<<" nodes "<<nodes-old<<" total "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" propdeleted "<<propdeleted<<" waydeleted "<<waydeleted<<" wayclauses "<<wayclauses<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  if(stopped){if(!ck.empty()){save_pending(ck,pending);cout<<"CHECKPOINT "<<pending.size()<<" states saved"<<endl;}cout<<"UNKNOWN interrupted or node limit"<<endl;return 0;}
  if(!ck.empty())save_pending(ck,{});
 }
 cout<<"EXHAUSTED all template subsets for requested goals; nodes "<<nodes<<" max "<<best<<endl;
}
