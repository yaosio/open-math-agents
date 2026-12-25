// Beam search over shortest-prefix action sets, with bidirectional bulk cuts,
// allowed-continuation reachability upper bounds and subset dominance.
// Heuristic beam truncation never claims global infeasibility.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;
int n,N,L,W;U full,T[14],OLD[14],EVEN;long long attempted=0,cut=0,pruned=0,dups=0,dom=0;
struct Node {array<uint16_t,14> a{};uint8_t x=0,used=0;int ecc=0,ub=0,available=0,close=0,ac=0;};
// Exact relabeling canonicalization. 64-bit colors only partition variables;
// all unresolved permutations are compared by their exact relabeled graph key.
uint64_t mix(uint64_t a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
string key(const Node&s){
 unsigned char E[7][7]={};
 for(int e=0;e<2*n;e++){unsigned m=s.a[e];while(m){int p=__builtin_ctz(m);m&=m-1;E[p/2][e/2]|=1<<((p%2)*2+e%2);}}
 uint64_t c[7],d[7];int order[7];
 for(int i=0;i<n;i++){c[i]=(s.x>>i&1)+2*E[i][i];order[i]=i;}
 for(int it=0;it<n;it++){
  for(int i=0;i<n;i++){uint64_t z=0,w=0;for(int j=0;j<n;j++)if(E[i][j]||E[j][i]){uint64_t h=mix(c[j]^((uint64_t(E[i][j])+16*E[j][i])<<48));z+=h;w+=h*h;}d[i]=mix(c[i]+mix(z)+mix(w));}
  int old=0,now=0;for(int i=0;i<n;i++){bool a=true,b=true;for(int j=0;j<i;j++){a&=c[i]!=c[j];b&=d[i]!=d[j];}old+=a;now+=b;}
  copy(d,d+n,c);if(now==n||old==now)break;
 }
 sort(order,order+n,[&](int a,int b){return tie(c[a],a)<tie(c[b],b);});
 string best;
 auto code=[&](){string z;z.resize(n*n+1);int x=0;for(int i=0;i<n;i++){if(s.x>>order[i]&1)x|=1<<i;for(int j=0;j<n;j++)z[i*n+j]=E[order[i]][order[j]];}z.back()=x;if(best.empty()||z<best)best=move(z);};
 auto recur=[&](auto&&self,int i)->void{if(i==n){code();return;}int j=i+1;while(j<n&&c[order[j]]==c[order[i]])j++;
 // True twins yield identical code under their interchange.
 bool twins=true;for(int k=i+1;k<j;k++){int a=order[i],b=order[k];if((s.x>>a&1)!=(s.x>>b&1)||E[a][a]!=E[b][b]||E[a][b]!=E[b][a])twins=false;
  for(int v=0;v<n;v++)if(v!=a&&v!=b&&(E[a][v]!=E[b][v]||E[v][a]!=E[v][b]))twins=false;}
 if(twins){self(self,j);return;}
 do{self(self,j);}while(next_permutation(order+i,order+j));
 };
 recur(recur,0);return best;
}
inline U bit(int i){return U(1)<<i;}
inline int pop(U x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
inline int first(U x){auto lo=(unsigned long long)x;return lo?__builtin_ctzll(lo):64+__builtin_ctzll((unsigned long long)(x>>64));}
using Mask=array<U,14>;
Mask masks(Node const&s){Mask a{};for(int e=0;e<2*n;e++){uint16_t m=s.a[e];while(m){int p=__builtin_ctz(m);m&=m-1;a[e]|=T[p];}a[e]&=OLD[e];}return a;}
U step(U fr,Mask const&m,bool rev=false){U nx=0;for(int i=0;i<n;i++){int z=1<<i;if(!rev)nx|=((fr&m[2*i])>>z)|((fr&m[2*i+1])<<z);else nx|=((fr<<z)&m[2*i])|((fr>>z)&m[2*i+1]);}return nx&full;}
int distances(Mask const&m,int start,int*d,bool rev=false){fill(d,d+N,255);U fr=bit(start),seen=fr;int t=0;while(fr){U q=fr;while(q){int u=first(q);q&=q-1;d[u]=t;}fr=step(fr,m,rev)&~seen;seen|=fr;t++;}return t-1;}
int counta(Node const&s){int r=0;for(int e=0;e<2*n;e++)r+=__builtin_popcount(s.a[e]);return r;}
void add(Node&s,int p,int e){s.a[e]|=1u<<p;if(s.a[e]&(1u<<(e^1)))s.a[e]=1u<<(e^1);else for(int j=0;j<n;j++)if((s.a[e]>>(2*j)&3)==3){s.a[e]=1u<<(e^1);break;}s.used=max({int(s.used),p/2+1,e/2+1});}
array<uint16_t,14> allowed(Mask const&m,int const*F,int x,int t){int R[128];distances(m,x,R,true);U bad[14]={};for(int u=0;u<N;u++)if(F[u]!=255)for(int i=0;i<n;i++){int v=u^(1<<i);if(F[u]+1+R[v]<t)bad[2*i+(v>>i&1)]|=bit(u);}array<uint16_t,14> a{};for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(p!=e&&!(T[p]&OLD[e]&bad[e]))a[e]|=1u<<p;return a;}
int ub_reach(Node const&s,int const*F,int t,array<uint16_t,14>const&allow){U good=bit(s.x);for(int u=0;u<N;u++)if(F[u]>t)good|=bit(u);Node v=s;v.a=allow;auto m=masks(v);U fr=bit(s.x),seen=fr,expire[129]={};
 for(int u=0;u<N;u++)if(F[u]<255)expire[F[u]]|=bit(u);
 // Every future vertex must be reached by its existing distance deadline.
 // At BFS layer j, a later arrival could not rescue a missed deadline.
 int j=t;while(fr){good&=~expire[j++];fr=step(fr,m)&good&~seen;seen|=fr;}
 // Each parity has a separate sequence of permissible arrival times.
 int count[2][256]={};U q=seen&~bit(s.x);
 while(q){int u=first(q);q&=q-1;count[__builtin_popcount(u^s.x)%2][F[u]]++;}
 int slot[2]={t+2,t+1},cap[2]={};
 for(int d=t+1;d<=255;d++)for(int z=0;z<2;z++)while(count[z][d]--){
   if(d==255||d>=slot[z]){cap[z]++;slot[z]+=2;}
 }
 int reach=t+min(2*cap[0]+1,2*cap[1]);
 if(reach<L)return reach;
 // Condensation of the eligible reachable graph. Tarjan emits sinks first.
 // Each continuation visits components at most once, and uses at most
 // the number of vertices in each component.
 int idx[128],low[128],comp[128],sz[128]={},dp[128]={},st[128],nc=0,tm=0,sp=0;
 fill(idx,idx+N,-1);fill(comp,comp+N,-1);U on=0;
 auto dfs=[&](auto&&self,int u)->void{
  idx[u]=low[u]=tm++;st[sp++]=u;on|=bit(u);
  U adj=step(bit(u),m)&seen;
  while(adj){int v=first(adj);adj&=adj-1;
   if(idx[v]<0){self(self,v);low[u]=min(low[u],low[v]);}
   else if(on&bit(v))low[u]=min(low[u],idx[v]);
  }
  if(low[u]==idx[u]){
    int v;U group=0;do{v=st[--sp];on&=~bit(v);comp[v]=nc;sz[nc]++;group|=bit(v);}while(v!=u);
    int tail=0;U out=step(group,m)&seen&~group;
    while(out){v=first(out);out&=out-1;if(comp[v]<0)abort();tail=max(tail,dp[comp[v]]);}
    int even=pop(group&EVEN),odd=sz[nc]-even;dp[nc]=min(sz[nc],2*min(even,odd)+1)+tail;nc++;
  }
 };
 dfs(dfs,s.x);return min(reach,t+dp[comp[s.x]]-1);}
string lit(int p){return string(p%2?"+":"-")+to_string(p/2+1);}
void output(Node const&s,int g,int d){cout<<"FOUND "<<d<<" goal "<<g<<" actions "<<counta(s)<<endl;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(s.a[e]>>p&1)cout<<lit(p)<<">"<<lit(e)<<" ";cout<<endl;if(n==7&&d>=51){ofstream f("answer-prefix-beam.txt");f<<"vars 7\n";for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(s.a[e]>>p&1)f<<"action "<<lit(p)<<" "<<lit(e)<<"\n";f<<"start 0000000\ngoal ";for(int i=0;i<n;i++)f<<(g>>i&1);f<<"\n";}}
int main(int argc,char**argv){n=argc>1?atoi(argv[1]):5;L=argc>2?atoi(argv[2]):29;W=argc>3?atoi(argv[3]):2000;N=1<<n;full=N==128?~U(0):(bit(N)-1);for(int u=0;u<N;u++)if(__builtin_popcount(u)%2==0)EVEN|=bit(u);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];vector<Node> beam(1);int best=0,t0=0;
 if(argc>4){ifstream f(argv[4]);int x,p,e;f>>t0>>x;beam[0].x=x;while(f>>p>>e)add(beam[0],p,e);beam[0].used=n;int F[128];best=distances(masks(beam[0]),0,F);if(F[x]!=t0)abort();cout<<"SEED at depth "<<t0<<" eccentricity "<<best<<endl;}
 auto start=chrono::steady_clock::now();
for(int t=t0;t<L;t++){
 vector<Node> q;unordered_set<string> seen;
 for(auto const&s:beam){auto m=masks(s);int F[128];distances(m,0,F);if(F[s.x]!=t)abort();auto al=allowed(m,F,s.x,t);
   for(int i=0;i<n;i++){if(i>s.used)continue;int v=s.x^(1<<i),e=2*i+(v>>i&1);if(F[v]<=t)continue;
     bool already=(m[e]&bit(s.x));uint16_t opts=already?0:al[e];
     auto process=[&](Node qn){attempted++;qn.x=v;auto k=key(qn);if(!seen.insert(k).second){dups++;return;}auto mm=masks(qn);int D[128];qn.ecc=distances(mm,0,D);if(D[v]!=t+1){cut++;return;}if(qn.ecc>=L){int g=0;while(D[g]!=qn.ecc)g++;output(qn,g,qn.ecc);exit(0);}qn.close=0;for(int u=0;u<N;u++)qn.close+=D[u]<=t+1;
      if(t+1+N-qn.close<L){pruned++;return;}
      auto aa=allowed(mm,D,v,t+1);qn.ub=ub_reach(qn,D,t+1,aa);if(qn.ub<L){pruned++;return;}qn.available=0;for(int e=0;e<2*n;e++)qn.available+=__builtin_popcount(aa[e]);qn.ac=counta(qn);q.push_back(qn);if(qn.ecc>best){best=qn.ecc;if(best>=L-8){int g=0;while(D[g]!=best)g++;cout<<"BEST "<<best<<" goal "<<g<<" actions "<<counta(qn)<<" at prefix "<<t+1<<endl;for(int ee=0;ee<2*n;ee++)for(int pp=0;pp<2*n;pp++)if(qn.a[ee]>>pp&1)cout<<lit(pp)<<">"<<lit(ee)<<" ";cout<<endl;}}};
     if(already){Node z=s;process(z);continue;}
     int used=max(int(s.used),i+1);
     while(opts){int p=__builtin_ctz(opts);opts&=opts-1;if(p/2>used||(s.x>>(p/2)&1)!=p%2)continue;Node z=s;add(z,p,e);process(z);}
   }
 }
 // A state reachable with a subset of selected actions at equal depth dominates
 // a superset. Cheap exact one-removal lookup; only use valid generated states.
 unordered_set<string> valid;for(auto const&s:q)valid.insert(key(s));vector<Node> nd;nd.reserve(q.size());
 for(auto&s:q){bool dominated=false;for(int e=0;e<2*n&&!dominated;e++){unsigned m=s.a[e];while(m){int p=__builtin_ctz(m);m&=m-1;Node z=s;z.a[e]&=~(1u<<p);if(valid.count(key(z))){dominated=true;break;}}}if(!dominated)nd.push_back(s);else dom++;}
 // Mix high current eccentricity with sparse reached balls and high continuation UB.
 vector<Node> out;unordered_set<string> picked;
 auto select=[&](auto cmp,int cap){sort(nd.begin(),nd.end(),cmp);for(auto const&s:nd){if((int)out.size()>=cap)break;if(picked.insert(key(s)).second)out.push_back(s);}};
 select([](Node const&a,Node const&b){return tie(a.ecc,a.ub,b.ac,b.close)>tie(b.ecc,b.ub,a.ac,a.close);},W/2);
 select([](Node const&a,Node const&b){return tie(a.ub,b.close,a.ecc,b.ac)>tie(b.ub,a.close,b.ecc,a.ac);},W);
 beam.swap(out);cout<<"depth "<<t+1<<" generated "<<q.size()<<" nondominated "<<nd.size()<<" beam "<<beam.size()<<" best eccentricity "<<best<<" attempted "<<attempted<<" shortcut "<<cut<<" upper-pruned "<<pruned<<" dedup "<<dups<<" dominance "<<dom<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 if(beam.empty()){cout<<"Empty retained beam (not global proof)"<<endl;break;}
}
cout<<"UNKNOWN heuristic beam best "<<best<<endl;
}
