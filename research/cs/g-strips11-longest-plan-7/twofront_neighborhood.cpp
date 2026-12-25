// Construct one common unary-action graph from both ends of a planned geodesic.
// At every step enforce forward prefix distance, reverse prefix distance,
// and no start->goal shortcut. Optionally choose the more constrained end.
// No successful search claims based on width-limited exhaustion.
#define main onefront_main
#include "prefix_collect.cpp"
#undef main
int G;long long middlecuts=0,layercuts=0,matchingcuts=0;int mode=0;
struct Bi {Node s;int y=0,t=0,r=0,ub=0,ac=0,open=0,ecc=0,meet=0;};
uint64_t mix(uint64_t a){a^=a>>30;a*=0xbf58476d1ce4e5b9ULL;a^=a>>27;a*=0x94d049bb133111ebULL;return a^(a>>31);}
string canonical_bi(const Bi &b){const auto&s=b.s;
 unsigned char E[7][7]={};
 for(int e=0;e<2*n;e++){unsigned m=s.a[e];while(m){int p=__builtin_ctz(m);m&=m-1;E[p/2][e/2]|=1<<((p%2)*2+e%2);}}
 uint64_t c[7],d[7];int order[7];
 for(int i=0;i<n;i++){c[i]=(s.x>>i&1)+2*(b.y>>i&1)+4*(G>>i&1)+8*E[i][i];order[i]=i;}
 for(int it=0;it<n;it++){
  for(int i=0;i<n;i++){uint64_t z=0,w=0;for(int j=0;j<n;j++)if(E[i][j]||E[j][i]){uint64_t h=mix(c[j]^((uint64_t(E[i][j])+16*E[j][i])<<48));z+=h;w+=h*h;}d[i]=mix(c[i]+mix(z)+mix(w));}
  int old=0,now=0;for(int i=0;i<n;i++){bool a=true,b=true;for(int j=0;j<i;j++){a&=c[i]!=c[j];b&=d[i]!=d[j];}old+=a;now+=b;}
  copy(d,d+n,c);if(now==n||old==now)break;
 }
 sort(order,order+n,[&](int a,int b){return tie(c[a],a)<tie(c[b],b);});
 string best;int yy=b.y;
 auto code=[&](){string z;z.resize(n*n+4);int x=0,y=0,g=0;for(int i=0;i<n;i++){if(s.x>>order[i]&1)x|=1<<i;if(b.y>>order[i]&1)y|=1<<i;if(G>>order[i]&1)g|=1<<i;for(int j=0;j<n;j++)z[i*n+j]=E[order[i]][order[j]];}z[n*n]=x;z[n*n+1]=y;z[n*n+2]=g;z[n*n+3]=b.t;if(best.empty()||z<best)best=move(z);};
 auto recur=[&](auto&&self,int i)->void{if(i==n){code();return;}int j=i+1;while(j<n&&c[order[j]]==c[order[i]])j++;
 // True twins yield identical code under their interchange.
 bool twins=true;for(int k=i+1;k<j;k++){int a=order[i],b=order[k];if((s.x>>a&1)!=(s.x>>b&1)||(yy>>a&1)!=(yy>>b&1)||(G>>a&1)!=(G>>b&1)||E[a][a]!=E[b][b]||E[a][b]!=E[b][a])twins=false;
  for(int v=0;v<n;v++)if(v!=a&&v!=b&&(E[a][v]!=E[b][v]||E[v][a]!=E[v][b]))twins=false;}
 if(twins){self(self,j);return;}
 do{self(self,j);}while(next_permutation(order+i,order+j));
 };
 recur(recur,0);return best;
}

string bkey(Bi const&b){auto k=key(b.s);k.push_back(b.y);k.push_back(b.t);return k;}
array<uint16_t,14> cutrules(Mask const&m,int const*F,int const*R,int limit){
 U bad[14]={};for(int u=0;u<N;u++)if(F[u]!=255)for(int i=0;i<n;i++){int v=u^(1<<i);if(F[u]+1+R[v]<limit)bad[2*i+(v>>i&1)]|=bit(u);}
 array<uint16_t,14>a{};for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(p!=e&&!(T[p]&OLD[e]&bad[e]))a[e]|=1u<<p;return a;
}
int main(int argc,char**argv){
 n=argc>1?atoi(argv[1]):5;L=argc>2?atoi(argv[2]):29;W=argc>3?atoi(argv[3]):1000;int w=argc>4?atoi(argv[4]):1;mode=argc>5?atoi(argv[5]):0;G=(argc>7?atoi(argv[7]):(1<<w)-1);N=1<<n;full=N==128?~U(0):(bit(N)-1);for(int u=0;u<N;u++)if(__builtin_popcount(u)%2==0)EVEN|=bit(u);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 array<uint16_t,14> restricted{},base{};restricted.fill((1u<<(2*n))-1);int budget=argc>8?atoi(argv[8]):0;if(argc>6){base.fill(0);ifstream f(argv[6]);int p,e;while(f>>p>>e)base[e]|=1<<p;if(budget==0)restricted=base;}
 auto extra=[&](Node const&a){int tot=0;for(int e=0;e<2*n;e++)tot+=__builtin_popcount(a.a[e]&~base[e]);return tot;};
 vector<Bi> beam(1);beam[0].y=G;beam[0].s.used=n;int best=0;auto start=chrono::steady_clock::now();
 for(int depth=0;depth<L;depth++){
  vector<Bi> q;unordered_set<string>seen;
  for(auto const&b:beam){
   auto m=masks(b.s);int F[128],R[128];distances(m,0,F);distances(m,G,R,true);
   if(F[b.s.x]!=b.t||R[b.y]!=b.r||F[G]<L)abort();
   auto al=cutrules(m,F,R,L);
   auto left=allowed(m,F,b.s.x,b.t);
   int FY[128];distances(m,b.y,FY);auto right=cutrules(m,FY,R,b.r);
   for(int e=0;e<2*n;e++)al[e]&=left[e]&right[e]&restricted[e];if(argc>6&&extra(b.s)>=budget)for(int e=0;e<2*n;e++)al[e]&=base[e]|b.s.a[e];
   // Candidate forward and backward effective edges, one rule if needed.
   struct Move{int bit,p,e;};vector<Move>ops[2];
   for(int i=0;i<n;i++){
    int v=b.s.x^(1<<i),e=2*i+(v>>i&1);
    if(F[v]>b.t && R[v]>=L-b.t-1 && __builtin_popcount(v^b.y)<=L-depth-1){
     if(m[e]&bit(b.s.x))ops[0].push_back({i,-1,e});
     else{unsigned p=al[e];while(p){int k=__builtin_ctz(p);p&=p-1;if((b.s.x>>(k/2)&1)==k%2)ops[0].push_back({i,k,e});}}
    }
    int u=b.y^(1<<i);e=2*i+(b.y>>i&1);
    if(R[u]>b.r && F[u]>=L-b.r-1 && __builtin_popcount(u^b.s.x)<=L-depth-1){
     if(m[e]&bit(u))ops[1].push_back({i,-1,e});
     else{unsigned p=al[e];while(p){int k=__builtin_ctz(p);p&=p-1;if((u>>(k/2)&1)==k%2)ops[1].push_back({i,k,e});}}
    }
   }
   // In a feasible completion both fronts have a next edge whenever depth<L.
   // Fail-first choice is complete on untruncated beam, since any chosen order
   // of extending a fixed solution's fronts is valid. Balance is heuristic.
   if(ops[0].empty()||ops[1].empty())continue;
   int side=(mode==1)?(b.t>b.r):(ops[1].size()<ops[0].size());if(mode==2)side=(b.t>b.r+3)?1:(b.r>b.t+3)?0:side;
   for(auto op:ops[side]){
    attempted++;Bi z=b;if(op.p>=0)z.s.a[op.e]|=1u<<op.p;if(argc>6&&extra(z.s)>budget)abort();if(!side){z.s.x^=1<<op.bit;z.t++;}else{z.y^=1<<op.bit;z.r++;}
    auto k=bkey(z);if(!seen.insert(k).second){dups++;continue;}
    auto mm=masks(z.s);int D[128],B[128];z.ecc=distances(mm,0,D);int eccr=distances(mm,G,B,true);
    if(D[z.s.x]!=z.t||B[z.y]!=z.r||D[G]<L){cut++;continue;}
    if(D[G]>=L&&D[G]<255){output(z.s,G,D[G]);return 0;}
    // Any walk of exactly L must have both lower/upper distance labels
    // at each middle vertex: F(u)>=absolute position and R(u)>=L-position.
    // If F+R<L, the entire graph already contradicts global bound.
    auto aa=cutrules(mm,D,B,L);auto l=allowed(mm,D,z.s.x,z.t);int DY[128];distances(mm,z.y,DY);auto rr=cutrules(mm,DY,B,z.r);
    for(int e=0;e<2*n;e++)aa[e]&=l[e]&rr[e]&restricted[e];if(argc>6&&extra(z.s)>=budget)for(int e=0;e<2*n;e++)aa[e]&=base[e]|z.s.a[e];
    // Middle path must avoid all vertices used by the two geodesic fronts
    // (or with existing distance <= either front depth).
    U good=bit(z.s.x)|bit(z.y);for(int u=0;u<N;u++)if(D[u]>z.t&&B[u]>z.r)good|=bit(u);
    Node a=z.s;a.a=aa;auto super=masks(a);
    U fr=bit(z.s.x),vis=fr;int pos=z.t;while(fr){U next=step(fr,super)&good&~vis;pos++;U t1=next;while(t1){int u=first(t1);t1&=t1-1;if(D[u]<pos)next&=~bit(u);}vis|=next;fr=next;}
    if(!(vis&bit(z.y))){middlecuts++;continue;}
    // Restrict further to vertices able to reach the reverse frontier.
    fr=bit(z.y);U rev=fr;pos=z.r;while(fr){U next=step(fr,super,true)&vis&~rev;pos++;U t1=next;while(t1){int u=first(t1);t1&=t1-1;if(B[u]<pos)next&=~bit(u);}rev|=next;fr=next;}
    if(!(rev&bit(z.s.x))){middlecuts++;continue;}
    int avail=pop(rev),gap=L-z.t-z.r;
    int parity=__builtin_popcount(z.s.x)%2;int same=pop(rev&(parity?~EVEN:EVEN)),opp=avail-same;
    z.ub=z.t+z.r+min(2*same-1,2*opp);
    if(z.ub<L){pruned++;continue;}
    // Exact-depth reachability in relaxed middle graph. Every actual
    // path vertex at absolute position h has F>=h and R>=L-h.
    U layers[129]={},back[129]={},allowed_at[129]={};
    layers[0]=bit(z.s.x);back[gap]=bit(z.y);
    for(int j=1;j<gap;j++){U candidates=rev&~(bit(z.s.x)|bit(z.y));
     while(candidates){int u=first(candidates);candidates&=candidates-1;if(D[u]>=z.t+j&&B[u]>=L-z.t-j)allowed_at[j]|=bit(u);}
    }
    allowed_at[gap]=bit(z.y);
    bool failed=false;for(int j=1;j<=gap;j++){layers[j]=step(layers[j-1],super)&allowed_at[j];if(!layers[j]){failed=true;break;}}
    if(failed){layercuts++;continue;}
    for(int j=gap-1;j>=1;j--)back[j]=step(back[j+1],super,true)&layers[j];
    // Each time layer must choose a different middle vertex. Maximum
    // bipartite matching is a necessary relaxation; no false negatives.
    int matched[128];fill(matched,matched+N,-1);vector<pair<int,int>>order;
    for(int j=1;j<gap;j++)order.emplace_back(pop(back[j]),j);sort(order.begin(),order.end());
    auto aug=[&](auto&&self,int j,U&used)->bool{
      U avail=back[j]&~used;
      while(avail){int u=first(avail);avail&=avail-1;if(used&bit(u))continue;used|=bit(u);
       if(matched[u]<0||self(self,matched[u],used)){matched[u]=j;return true;}}
      return false;
    };
    for(auto [num,j]:order){U used=0;if(!aug(aug,j,used)){failed=true;break;}}
    if(failed){matchingcuts++;continue;}
    z.ac=counta(z.s);z.open=0;for(int e=0;e<2*n;e++)z.open+=__builtin_popcount(aa[e]);z.meet=__builtin_popcount(z.s.x^z.y);
    best=max(best,max(z.ecc,eccr));q.push_back(z);
   }
  }
  unordered_set<string>valid;for(auto&b:q)valid.insert(bkey(b));vector<Bi>nd;for(auto&b:q){bool dominated=false;for(int e=0;e<2*n&&!dominated;e++){unsigned m=b.s.a[e];while(m){int p=__builtin_ctz(m);m&=m-1;Bi z=b;z.s.a[e]&=~(1u<<p);if(valid.count(bkey(z))){dominated=true;break;}}}if(dominated)dom++;else nd.push_back(b);}
  vector<Bi>next;unordered_set<string>picked;auto select=[&](auto cmp,int cap){sort(nd.begin(),nd.end(),cmp);for(auto&z:nd){if((int)next.size()>=cap)break;if(picked.insert(bkey(z)).second)next.push_back(z);}};
  select([](Bi const&a,Bi const&b){return tie(a.ecc,a.ub,b.ac)>tie(b.ecc,b.ub,a.ac);},W/3);
  select([](Bi const&a,Bi const&b){return tie(a.ub,a.open,b.ac)>tie(b.ub,b.open,a.ac);},2*W/3);
  select([](Bi const&a,Bi const&b){return tie(a.open,b.ac,a.ub,a.ecc)>tie(b.open,a.ac,b.ub,b.ecc);},W);
  beam.swap(next);cout<<"depth "<<depth+1<<" gen "<<q.size()<<" nondom "<<nd.size()<<" beam "<<beam.size()<<" best eccentricity "<<best<<" attempted "<<attempted<<" shortcut "<<cut<<" middle-cut "<<middlecuts<<" layer "<<layercuts<<" matching "<<matchingcuts<<" capacity "<<pruned<<" dedup "<<dups<<" dom "<<dom<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  if(beam.empty())break;
 }
 cout<<"UNKNOWN retained bidirectional beam only"<<endl;
}
