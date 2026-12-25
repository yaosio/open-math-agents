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
long long nodes=0,unreachable=0,guaranteedcut=0,forced=0,invalid=0;int best=0;long long limit=0;bool stopped=false;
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
bool dfs(S const&s){
 if(stopped)return false;if(limit&&nodes>=limit){stopped=true;return false;}nodes++;
 auto a=avail(s);int D[128];distances(a,0,D);int d=D[goal];if(d==255){unreachable++;return false;}if(d>best){best=d;if(best>=L-2)cout<<"BEST "<<best<<" goal "<<goal<<" nodes "<<nodes<<endl;}
 if(d>=L){output(node(s),goal,d);return true;}
 auto m=guaranteed(s);if(gd(m)<L){guaranteedcut++;return false;}
 auto opts=support(s,a,m,D);if(opts.empty())abort();
 S parent=s;vector<Move>live;
 for(auto op:opts){S child=parent;if(!del(child,op.e,op.g)||gd(avail(child))==255){forced++;if(!addcl(parent,op.e,op.g)){invalid++;return false;}continue;}
  int nd=gd(avail(child));if(nd>=L){output(node(child),goal,nd);return true;}
  op.score=nd*32+__builtin_popcount(op.g);live.push_back(op);
 }
 sort(live.begin(),live.end(),[](Move const&a,Move const&b){return a.score>b.score;});
 for(auto op:live){
  S child=parent;
  // Some earlier forced/required clauses may now make deletion impossible.
  if(del(child,op.e,op.g)){if(dfs(child))return true;if(stopped)return false;}else invalid++;
  if(!addcl(parent,op.e,op.g)){invalid++;return false;}
 }
 return false;
}

int main(int argc,char**argv){
 n=7;L=51;N=1<<n;full=~U(0);for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2){T[p]|=bit(u);truth[u]|=1u<<p;}for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 INT[0]=full;for(int m=1;m<(1<<(2*n));m++){int p=__builtin_ctz(m),a=m&(m-1);UNI[m]=UNI[a]|T[p];INT[m]=INT[a]&T[p];}
 S base;ifstream f(argv[1]);int p,e;while(f>>p>>e)base.a[e]|=1u<<p;
 int size=atoi(argv[2]),begin=atoi(argv[3]),end=atoi(argv[4]);limit=atoll(argv[5]);
 vector<pair<int,int>>extras;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(p!=e&&!(base.a[e]>>p&1))extras.push_back({p,e});
 vector<vector<pair<int,int>>>groups;for(auto r:extras){if(groups.empty()||groups.back().size()==size)groups.emplace_back();groups.back().push_back(r);}
 vector<array<int,3>>pairs;for(int i=0;i<(int)groups.size();i++)for(int j=i;j<(int)groups.size();j++)for(int k=j;k<(int)groups.size();k++)pairs.push_back({i,j,k});
 cout<<"group size "<<size<<" groups "<<groups.size()<<" templates "<<pairs.size()<<endl;end=min(end,(int)pairs.size());
 auto start=chrono::steady_clock::now();long long total=0;int unresolved=0;
 for(int k=begin;k<end;k++){auto[i,j,l]=pairs[k];S s=base;for(auto[p,e]:groups[i])s.a[e]|=1u<<p;for(auto[p,e]:groups[j])s.a[e]|=1u<<p;for(auto[p,e]:groups[l])s.a[e]|=1u<<p;
  nodes=unreachable=guaranteedcut=forced=invalid=0;best=0;stopped=false;
  int F[128];distances(avail(s),0,F);vector<int>gs;for(int v=1;v<N;v++)if(__builtin_popcount(v)%2)gs.push_back(v);sort(gs.begin(),gs.end(),[&](int a,int b){return F[a]>F[b];});
  for(int g:gs){goal=g;if(dfs(s)){cout<<"FOUND template "<<k<<endl;return 0;}if(stopped)break;}
  total+=nodes;unresolved+=stopped;cout<<"template "<<k<<" groups "<<i<<","<<j<<","<<l<<" "<<(stopped?"UNKNOWN":"EXACT")<<" nodes "<<nodes<<" best "<<best<<" total "<<total<<" unresolved "<<unresolved<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"DONE range "<<begin<<" "<<end<<" unresolved "<<unresolved<<endl;
}
