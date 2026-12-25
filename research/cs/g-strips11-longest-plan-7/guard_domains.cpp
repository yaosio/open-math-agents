// Exact factored guard-domain search over canonical OR functions.
// For each direction keep its DOMAIN of canonical configurations:
// absent/positive/negative guard per other variable, or unconditional.
// This encodes all transition graphs without redundant guard pairs.
// Branch on first disabled edge of a short route by intersecting the
// effect's domain; guarantee/availability are exact edgewise projections.
#define main collect_main
#include "prefix_collect.cpp"
#undef main
using B=bitset<730>;
vector<uint16_t> CFG[14];vector<U> TRANS[14];B enabled[14][128],contains[14][14];
struct S{array<B,14>k;};
int goal;long long nodes=0,unreachable=0,guaranteedcut=0,windowcut=0,layercut=0,matchcut=0,forced=0,propdeleted=0,propcut=0,requirecuts=0;int best=0,minreset=0;long long limit=0;bool stopped=false,allused=false;uint16_t truth[128];
void init(){
 for(int e=0;e<2*n;e++){
  vector<int>vars;for(int i=0;i<n;i++)if(i!=e/2)vars.push_back(i);
  int M=1;for(int i:vars)M*=3;for(int j=0;j<M;j++){int q=j;uint16_t a=0;for(int i:vars){int v=q%3;q/=3;if(v)a|=1u<<(2*i+v-1);}CFG[e].push_back(a);}CFG[e].push_back(1u<<(e^1));
  for(size_t j=0;j<CFG[e].size();j++){unsigned a=CFG[e][j];U trans=0;while(a){int p=__builtin_ctz(a);a&=a-1;trans|=T[p];contains[e][p].set(j);}trans&=OLD[e];TRANS[e].push_back(trans);while(trans){int u=first(trans);trans&=trans-1;enabled[e][u].set(j);}}
 }
}
pair<Mask,Mask> graphs(S const&s){
 Mask a{},m{};
 for(int e=0;e<2*n;e++){
  if(s.k[e].none())abort();U un=0,inter=OLD[e];
  if(s.k[e].test(CFG[e].size()-1))un=OLD[e];if(s.k[e].test(0))inter=0;
  if(un==OLD[e]&&!inter){a[e]=un;m[e]=inter;continue;}
  for(size_t j=s.k[e]._Find_first();j<730;j=s.k[e]._Find_next(j)){
   U t=TRANS[e][j];un|=t;inter&=t;if(un==OLD[e]&&!inter)break;
  }
  a[e]=un;m[e]=inter;
 }
 return {a,m};
}
Mask avail(S const&s){return graphs(s).first;}
Mask guaranteed(S const&s){return graphs(s).second;}
int gd(Mask const&m){U fr=1,seen=1;int d=0;while(fr){if(fr&bit(goal))return d;fr=step(fr,m)&~seen;seen|=fr;d++;}return 255;}
Node node(S const&s){Node b;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if((s.k[e]&contains[e][p]).any())b.a[e]|=1u<<p;return b;}
struct Move{int e,u,score;};
vector<Move> support(S const&s,Mask const&a,Mask const&m,int const*D){
 int c[128],par[128],pe[128];fill(c,c+N,1000);c[0]=0;
 for(int h=1;h<=D[goal];h++)for(int v=0;v<N;v++)if(D[v]==h)
  for(int i=0;i<n;i++){int u=v^(1<<i),e=2*i+(v>>i&1);if(D[u]!=h-1||!(a[e]&bit(u)))continue;int cost=c[u]+(!(m[e]&bit(u)));if(cost<c[v]){c[v]=cost;par[v]=u;pe[v]=e;}}
 vector<Move>z;int v=goal;while(v){int u=par[v],e=pe[v];if(!(m[e]&bit(u))){bool duplicate=false;for(auto&q:z)duplicate|=q.e==e&&((s.k[e]&enabled[e][q.u])==(s.k[e]&enabled[e][u]));if(!duplicate)z.push_back({e,u,0});}v=u;}
 return z;
}
bool propagate(S&s){
 while(true){
  auto [a,m]=graphs(s);int H[128],J[128];distances(m,0,H);if(H[goal]<L)return false;distances(m,goal,J,true);
  B bad[14];
  for(int u=0;u<N;u++)if(H[u]+1<L)for(int i=0;i<n;i++){int v=u^(1<<i),e=2*i+(v>>i&1);if(H[u]+1+J[v]<L)bad[e]|=enabled[e][u];}
  bool changed=false;for(int e=0;e<2*n;e++){B k=s.k[e]&~bad[e];if(k.none())return false;if(k!=s.k[e]){propdeleted+=(s.k[e]^k).count();s.k[e]=k;changed=true;}}
  if(!changed)return true;
 }
}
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


bool dfs(S s){
 if(stopped)return false;if(limit&&nodes>=limit){stopped=true;return false;}nodes++;
 if(allused)for(int i=0;i<n;i++){s.k[2*i+1].reset(0);if(s.k[2*i+1].none())return false;if(!(goal>>i&1)){s.k[2*i].reset(0);if(s.k[2*i].none())return false;}}
 int canreset=0;for(int i=0;i<n;i++)canreset+=s.k[2*i].count()>size_t(s.k[2*i].test(0));
 if(canreset<minreset)return false;if(canreset==minreset)for(int i=0;i<n;i++)if(s.k[2*i].count()>size_t(s.k[2*i].test(0)))s.k[2*i].reset(0);
 if(!propagate(s)){propcut++;return false;}
 auto [a,m]=graphs(s);int D[128];distances(a,0,D);int d=D[goal];if(d==255){unreachable++;return false;}if(d>best){best=d;if(best>=L-2)cout<<"BEST "<<best<<" nodes "<<nodes<<endl;}
 if(d>=L){output(node(s),goal,d);return true;}
 U domains[129]={};if(!windowok(a,m,D,domains)){windowcut++;return false;}
 auto opts=support(s,a,m,D);if(opts.empty())abort();
 // Force canonical configurations that are compatible with mandatory
 // layer transitions with a common effect (union of possible source
 // guards). A required effect is a union of its enabled-edge domains.
 for(int j=0;j<L;j++){
  int which=-1,count=0;B need;
  for(int i=0;i<n;i++){int z=1<<i;U q[2]={domains[j]&a[2*i]&(domains[j+1]<<z),domains[j]&a[2*i+1]&(domains[j+1]>>z)};
   for(int sign=0;sign<2;sign++)if(q[sign]){int e=2*i+sign;which=e;count++;need.reset();while(q[sign]){int u=first(q[sign]);q[sign]&=q[sign]-1;need|=enabled[e][u];}}
  }
  if(count==0)return false;if(count==1){B k=s.k[which]&need;if(k.none())return false;if(k!=s.k[which]){s.k[which]=k;return dfs(s);}}
 }
 for(auto op:opts){S child=s;child.k[op.e]&=enabled[op.e][op.u];if(child.k[op.e].none()||gd(guaranteed(child))<L){requirecuts++;s.k[op.e]&=~enabled[op.e][op.u];if(s.k[op.e].none())return false;return dfs(s);}}
 S parent=s;vector<Move>live;
 for(auto op:opts){
  S child=parent;auto old=child.k[op.e];child.k[op.e]&=~enabled[op.e][op.u];
  if(child.k[op.e].none()||gd(avail(child))==255){forced++;parent.k[op.e]&=enabled[op.e][op.u];if(parent.k[op.e].none())return false;continue;}
  int nd=gd(avail(child));if(nd>=L){output(node(child),goal,nd);return true;}
  op.score=nd*1024+(old^child.k[op.e]).count();live.push_back(op);
 }
 sort(live.begin(),live.end(),[](Move const&a,Move const&b){return a.score>b.score;});
 for(auto op:live){S child=parent;child.k[op.e]&=~enabled[op.e][op.u];if(child.k[op.e].any()&&dfs(child))return true;if(stopped)return false;parent.k[op.e]&=enabled[op.e][op.u];if(parent.k[op.e].none())return false;}
 if(nodes%1000000==0)cout<<"PROGRESS nodes "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" configdeleted "<<propdeleted<<endl;
 return false;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);L=atoi(argv[2]);int w=atoi(argv[3]);goal=(1<<w)-1;limit=argc>4?atoll(argv[4]):0;allused=argc>5&&atoi(argv[5]);N=1<<n;full=N==128?~U(0):(bit(N)-1);
 for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}for(int e=0;e<2*n;e++)OLD[e]=T[e^1];init();
 while(minreset<n&&((n-minreset+1)*(1<<minreset)-1)<L)minreset++;
 S s;for(int e=0;e<2*n;e++)for(size_t j=0;j<CFG[e].size();j++)s.k[e].set(j);
 cout<<"canonical configs per effect "<<CFG[0].size()<<" goal "<<goal<<" minreset "<<minreset<<endl;
 auto start=chrono::steady_clock::now();bool ok=dfs(s);cout<<(ok?"FOUND":stopped?"UNKNOWN":"EXHAUSTED")<<" nodes "<<nodes<<" best "<<best<<" windowcut "<<windowcut<<" configdeleted "<<propdeleted<<" propcut "<<propcut<<" forced "<<forced<<" requirecuts "<<requirecuts<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
