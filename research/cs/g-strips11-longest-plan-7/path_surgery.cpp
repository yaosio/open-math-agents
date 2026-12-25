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
 // Reachability across exact layers; repeated vertices allowed in this
 // relaxation, so failure is conclusive.
 layers[0]=1;for(int j=1;j<=L;j++){layers[j]=step(layers[j-1],a)&allowed_at[j];if(!layers[j]){layercut++;return false;}}
 // Restrict time assignments to vertices also lying on a layered walk
 // ending at goal, then check distinct-vertex matching.
 U back[129]={};back[L]=bit(goal);for(int j=L-1;j>=1;j--)back[j]=step(back[j+1],a,true)&layers[j];
 int matched[128];fill(matched,matched+N,-1);vector<pair<int,int>>order;for(int j=1;j<L;j++)order.emplace_back(pop(back[j]),j);sort(order.begin(),order.end());
 auto aug=[&](auto&&self,int j,U&seen)->bool{U q=back[j]&~seen;while(q){int v=first(q);q&=q-1;if(seen&bit(v))continue;seen|=bit(v);if(matched[v]<0||self(self,matched[v],seen)){matched[v]=j;return true;}}return false;};
 for(auto [num,j]:order){U seen=0;if(!aug(aug,j,seen)){matchcut++;return false;}}
 for(int j=0;j<=L;j++)domains[j]=back[j];domains[0]=1;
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
 for(int j=1;j<L;j++)if(pop(domain[j])==1){int u=first(domain[j]);fixed.push_back({u,j});int F[128],R[128];distances(m,u,F);distances(m,u,R,true);for(int v=0;v<N;v++){H[v]=min(H[v],j+F[v]);J[v]=min(J[v],L-j+R[v]);}}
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
bool dfs(S const&input){
 S s=input;if(allused){for(int i=0;i<n;i++)if(!addcl(s,2*i+1,s.a[2*i+1])||(!(goal>>i&1)&&!addcl(s,2*i,s.a[2*i])))return false;}
 int reset=0;for(int i=0;i<n;i++)reset+=s.a[2*i]!=0;if(reset<minreset)return false;if(reset==minreset)for(int i=0;i<n;i++)if(s.a[2*i]&&!addcl(s,2*i,s.a[2*i]))return false;
 if(stopped||interrupted||(limit&&nodes>=limit)){stopped=true;pending.push_back(s);return false;}nodes++;if(!propagate(s)){propcut++;return false;}if(nodes%1000000==0)cout<<"PROGRESS nodes "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" propdeleted "<<propdeleted<<" waydeleted "<<waydeleted<<" wayclauses "<<wayclauses<<endl;
 auto a=avail(s);int D[128];distances(a,0,D);int d=D[goal];if(d==255){unreachable++;return false;}if(d>best){best=d;if(best>=L-2)cout<<"BEST "<<best<<" goal "<<goal<<" nodes "<<nodes<<endl;}
 if(d>=L){output(node(s),goal,d);return true;}
 auto m=guaranteed(s);if(gd(m)<L){guaranteedcut++;return false;}U domains[129]={};if(!windowok(a,m,D,domains)){windowcut++;return false;}int wp=waypoint(s,m,domains);if(wp<0){waycut++;return false;}if(wp>0)return dfs(s);
 auto opts=support(s,a,m,D);if(opts.empty())abort();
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

// Search local *state path* surgeries of a known near-record geodesic.
// Every candidate of 51 edges defines forbidden forward chords and
// required OR-guard transitions. Exact deletion only for surviving
// patterns, so action-set enumeration is avoided.
long long words=0,candidates=0,directpass=0,exactnodes=0,unknown=0;int maxwindow=4,basegoal;vector<int>P;unordered_set<string>seenPaths;chrono::steady_clock::time_point started;bool found=false;long long maxwords=0;
bool check_path(vector<int>const&q,int offset=0){
 if((int)q.size()<52)return false;vector<int>p;int base=q[offset];for(int j=offset;j<offset+52;j++)p.push_back(q[j]^base);candidates++;
 int pos[128];fill(pos,pos+N,-1);for(int j=0;j<52;j++){if(pos[p[j]]>=0)abort();pos[p[j]]=j;}
 S s;for(int e=0;e<2*n;e++)s.a[e]=((1u<<(2*n))-1)&~(1u<<e);
 // Every direct forward chord would contradict a 51-edge geodesic.
 for(int j=0;j<52;j++){int u=p[j];for(int i=0;i<n;i++){int v=u^(1<<i);if(pos[v]>j+1){int e=2*i+(v>>i&1);s.a[e]&=~truth[u];}}}
 for(int j=0;j<51;j++){int u=p[j],v=p[j+1],i=__builtin_ctz(u^v),e=2*i+(v>>i&1);if(!addcl(s,e,s.a[e]&truth[u]))return false;}
 string key;for(int u:p)key.push_back(u);if(!seenPaths.insert(key).second)return false;
 directpass++;goal=p.back();L=51;allused=true;minreset=4;
 if(!propagate(s))return false;
 int d=gd(avail(s));if(d==255)return false;if(d>=51){output(node(s),goal,d);return true;}
 nodes=0;limit=100000;stopped=false;pending.clear();bool ok=dfs(s);exactnodes+=nodes;unknown+=stopped;if(ok)return true;
 return false;
}
bool test_candidate(vector<int>const&q){if((int)q.size()>=52){if(check_path(q,0))return true;if((int)q.size()>52&&check_path(q,1))return true;}return false;}
void surgery(){
 int len=P.size()-1;U occupied=0;for(int u:P)occupied|=bit(u);
 // Extend at either endpoint (or both for length49).
 for(int i=0;i<n;i++){int u=P.front()^(1<<i),v=P.back()^(1<<i);
  if(!(occupied&bit(u))){vector<int>q=P;q.insert(q.begin(),u);if(test_candidate(q)){found=true;return;}
   if(len==49)for(int j=0;j<n;j++){int w=u^(1<<j);if(w!=u&&!(occupied&bit(w))){vector<int>qq=q;qq.insert(qq.begin(),w);if(test_candidate(qq)){found=true;return;}}}}
  if(!(occupied&bit(v))){vector<int>q=P;q.push_back(v);if(test_candidate(q)){found=true;return;}
   if(len==49)for(int j=0;j<n;j++){int w=v^(1<<j);if(!(occupied&bit(w))&&w!=v){vector<int>qq=q;qq.push_back(w);if(test_candidate(qq)){found=true;return;}}}}
  if(len==49&&!(occupied&bit(u)))for(int j=0;j<n;j++){int w=P.back()^(1<<j);if(w!=u&&!(occupied&bit(w))){vector<int>q=P;q.insert(q.begin(),u);q.push_back(w);if(test_candidate(q)){found=true;return;}}}
 }
 // Replace a window by a simple detour two edges longer; trim one
 // endpoint if length52. New internal vertices disjoint from retained path.
 for(int k=1;k<=maxwindow;k++)for(int l=0;l+k<=len;l++){
  int r=l+k,u=P[l],v=P[r];U used=occupied;for(int j=l+1;j<r;j++)used&=~bit(P[j]);used&=~bit(v);vector<int>middle{u};
  auto rec=[&](auto&&self,int x,int rem,U vis)->void{
   if(found)return;if(__builtin_popcount(x^v)>rem)return;
   if(rem==0){if(x==v){vector<int>q(P.begin(),P.begin()+l);q.insert(q.end(),middle.begin(),middle.end());q.insert(q.end(),P.begin()+r+1,P.end());if(test_candidate(q))found=true;}return;}
   if(x==v)return;
   for(int i=0;i<n;i++){int y=x^(1<<i);if(vis&bit(y))continue;if(y==v&&rem!=1)continue;middle.push_back(y);self(self,y,rem-1,vis|bit(y));middle.pop_back();if(found)return;}
  };
  rec(rec,u,k+2,used);
  if(found)return;
 }
}
int main(int argc,char**argv){
 n=7;N=128;L=51;full=~U(0);maxwindow=argc>2?atoi(argv[2]):4;maxwords=argc>3?atoll(argv[3]):0;
 for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}for(int e=0;e<2*n;e++)OLD[e]=T[e^1];INT[0]=full;for(int m=1;m<(1<<(2*n));m++){int p=__builtin_ctz(m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
 S seed;ifstream f(argv[1]);int p,e;while(f>>p>>e)seed.a[e]|=1u<<p;auto a=avail(seed);int F[128],R[128];int len=distances(a,0,F);basegoal=0;while(F[basegoal]!=len)basegoal++;
 if(len<49||len>50)abort();distances(a,basegoal,R,true);P={0};started=chrono::steady_clock::now();
 auto walk=[&](auto&&self,int u)->void{if(found||(maxwords&&words>=maxwords))return;if(u==basegoal){words++;surgery();if(words%100==0)cout<<"words "<<words<<" candidates "<<candidates<<" directpass "<<directpass<<" exactnodes "<<exactnodes<<" unknown "<<unknown<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-started).count()<<endl;return;}
  for(int i=0;i<n;i++){int v=u^(1<<i),e=2*i+(v>>i&1);if((a[e]&bit(u))&&F[v]==F[u]+1&&F[v]+R[v]==len){P.push_back(v);self(self,v);P.pop_back();if(found||(maxwords&&words>=maxwords))return;}}
 };
 walk(walk,0);cout<<(found?"FOUND":"UNKNOWN or restricted exhaustion")<<" words "<<words<<" candidates "<<candidates<<" directpass "<<directpass<<" exactnodes "<<exactnodes<<" unknown "<<unknown<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-started).count()<<endl;
}
