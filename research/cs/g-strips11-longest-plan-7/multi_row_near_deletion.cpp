// Exact two-signed-effect-row replacement with reachability dominance.
// If A subset B and R(A)=R(B) in a fixed base, that equality remains
// after any common added edges, and distances in B cannot exceed A.
// Retain inclusion-minimal enabled guards per single-row reach signature.
#define main prefix_main
#include "prefix_collect.cpp"
#undef main
using Reach=array<U,128>;
struct Row{uint16_t guard;U mask;};
vector<Row> rows(int e){
 vector<Row>r;int k=1;for(int i=0;i<n-1;i++)k*=3;
 for(int z=0;z<k;z++){int t=z;Row a{0,0};for(int j=0;j<n;j++)if(j!=e/2){int v=t%3;t/=3;if(v){int p=2*j+v-1;a.guard|=1<<p;a.mask|=T[p];}}a.mask&=OLD[e];r.push_back(a);}
 r.push_back({uint16_t(1<<(e^1)),OLD[e]});
 sort(r.begin(),r.end(),[](Row a,Row b){int x=pop(a.mask),y=pop(b.mask);return x!=y?x<y:a.guard<b.guard;});
 return r;
}
Reach reach(Mask const&m){Reach R{};for(int s=0;s<N;s++){U f=bit(s),v=f;while((f=step(f,m)&~v))v|=f;R[s]=v;}return R;}
void insert(Reach&R,int u,int v){if(R[u]&bit(v))return;U t=R[v],p=bit(u);for(int x=0;x<N;x++)if(R[x]&p)R[x]|=t;}
Reach extend(Reach R,int e,U a){while(a){int u=first(a);a&=a-1;insert(R,u,u^(1<<(e/2)));}return R;}
string sig(Reach const&R){return string((char*)R.data(),N*sizeof(U));}
vector<Row> minimal(Reach const&R,int e,vector<Row>const&r,bool control=false){
 unordered_map<string,vector<Row>>seen;vector<Row>v;
 for(auto a:r){auto S=extend(R,e,a.mask);auto&z=seen[sig(S)];bool dom=false;for(auto b:z)if((a.mask&b.mask)==b.mask){dom=true;break;}
  if(!dom){z.push_back(a);v.push_back(a);}
 }
 return v;
}
// For non-tautological OR rows, mask inclusion is literal-set inclusion.
// If removing any literal preserves reachability, every superset is
// nonminimal. Therefore only extend sets whose every immediate subset
// survived; reuse the closure of one parent.
vector<Row> minimal_fast(Reach const&R,int e,vector<Row>const&r){
 static vector<Reach> rr(730);static array<int,1<<14>idx;
 if(rr.size()<r.size())rr.resize(r.size());
 vector<int>valid(r.size());vector<Row>v;
 // Input may itself be a prefiltered family, but all subsets must exist
 // for the downward-closed generation. Use the complete row catalogue
 // when called with a filtered list, then intersect afterwards.
 int complete=1;for(int j=1;j<n;j++)complete*=3;complete++;if(r.size()!=size_t(complete)){
  auto all=rows(e);auto x=minimal_fast(R,e,all);vector<Row>out;
  unordered_set<uint16_t>S;for(auto a:r)S.insert(a.guard);
  for(auto a:x)if(S.count(a.guard))out.push_back(a);
  return out;
 }
 for(int z=0;z<(int)r.size();z++)idx[r[z].guard]=z;
 for(int z=0;z<(int)r.size();z++){
  auto a=r[z];
  if(!a.guard){rr[z]=R;valid[z]=1;v.push_back(a);continue;}
  if(a.guard==(1<<(e^1))){auto S=extend(R,e,a.mask);bool dom=false;for(int j=0;j<z;j++)if(valid[j]&&rr[j]==S){dom=true;break;}if(!dom){rr[z]=S;valid[z]=1;v.push_back(a);}continue;}
  bool skip=false;int g=a.guard;
  while(g){int l=__builtin_ctz(g);g&=g-1;if(!valid[idx[a.guard^(1<<l)]]){skip=true;break;}}
  if(skip)continue;
  int l=__builtin_ctz(a.guard);auto S=extend(rr[idx[a.guard^(1<<l)]],e,T[l]&OLD[e]);
  g=a.guard;while(g){int l=__builtin_ctz(g);g&=g-1;if(rr[idx[a.guard^(1<<l)]]==S){skip=true;break;}}
  if(!skip){rr[z]=S;valid[z]=1;v.push_back(a);}
 }
 return v;
}
vector<Row> minimal_fast2(Reach const&R,int e,vector<Row>const&r){
 static vector<Reach> rr(730);static array<int,1<<14>idx;
 if(rr.size()<r.size())rr.resize(r.size());
 vector<int>valid(r.size());vector<U>allowed(r.size());vector<Row>v;
 auto allow=[&](Reach const&S){U a=0,m=OLD[e];while(m){int u=first(m);m&=m-1;if(S[u]&bit(u^(1<<(e/2))))a|=bit(u);}return a;};
 // Input may itself be a prefiltered family, but all subsets must exist
 // for the downward-closed generation. Use the complete row catalogue
 // when called with a filtered list, then intersect afterwards.
 int complete=1;for(int j=1;j<n;j++)complete*=3;complete++;if(r.size()!=size_t(complete)){
  auto all=rows(e);auto x=minimal_fast2(R,e,all);vector<Row>out;
  unordered_set<uint16_t>S;for(auto a:r)S.insert(a.guard);
  for(auto a:x)if(S.count(a.guard))out.push_back(a);
  return out;
 }
 for(int z=0;z<(int)r.size();z++)idx[r[z].guard]=z;
 for(int z=0;z<(int)r.size();z++){
  auto a=r[z];
  if(!a.guard){rr[z]=R;allowed[z]=allow(R);valid[z]=1;v.push_back(a);continue;}
  if(a.guard==(1<<(e^1))){bool dom=false;for(int j=0;j<z;j++)if(valid[j]&&!(a.mask&~allowed[j])){dom=true;break;}if(!dom){rr[z]=extend(R,e,a.mask);allowed[z]=allow(rr[z]);valid[z]=1;v.push_back(a);}continue;}
  bool skip=false;int g=a.guard;
  while(g){int l=__builtin_ctz(g);g&=g-1;int parent=idx[a.guard^(1<<l)];if(!valid[parent]||!(a.mask&~allowed[parent])){skip=true;break;}}
  if(skip)continue;
  int l=__builtin_ctz(a.guard);auto S=extend(rr[idx[a.guard^(1<<l)]],e,T[l]&OLD[e]);
  rr[z]=S;allowed[z]=allow(S);valid[z]=1;v.push_back(a);
 }
 return v;
}
struct Delta{Row row;U changed;};
vector<Delta> minimal_delta(Reach const&R,int e,vector<Row>const&r){
 static vector<Reach> rr(730);static array<int,1<<14>idx;
 if(rr.size()<r.size())rr.resize(r.size());
 vector<int>valid(r.size());vector<U>allowed(r.size());vector<Delta>v;
 auto push=[&](Row a,Reach const&S){U delta=0;for(int u=0;u<N;u++)if(S[u]!=R[u])delta|=bit(u);v.push_back({a,delta});};
 auto allow=[&](Reach const&S){U a=0,m=OLD[e];while(m){int u=first(m);m&=m-1;if(S[u]&bit(u^(1<<(e/2))))a|=bit(u);}return a;};
 // Input may itself be a prefiltered family, but all subsets must exist
 // for the downward-closed generation. Use the complete row catalogue
 // when called with a filtered list, then intersect afterwards.
 int complete=1;for(int j=1;j<n;j++)complete*=3;complete++;if(r.size()!=size_t(complete)){
  auto all=rows(e);auto x=minimal_delta(R,e,all);vector<Delta>out;
  unordered_set<uint16_t>S;for(auto a:r)S.insert(a.guard);
  for(auto a:x)if(S.count(a.row.guard))out.push_back(a);
  return out;
 }
 for(int z=0;z<(int)r.size();z++)idx[r[z].guard]=z;
 for(int z=0;z<(int)r.size();z++){
  auto a=r[z];
  if(!a.guard){rr[z]=R;allowed[z]=allow(R);valid[z]=1;push(a,rr[z]);continue;}
  if(a.guard==(1<<(e^1))){bool dom=false;for(int j=0;j<z;j++)if(valid[j]&&!(a.mask&~allowed[j])){dom=true;break;}if(!dom){rr[z]=extend(R,e,a.mask);allowed[z]=allow(rr[z]);valid[z]=1;push(a,rr[z]);}continue;}
  bool skip=false;int g=a.guard;
  while(g){int l=__builtin_ctz(g);g&=g-1;int parent=idx[a.guard^(1<<l)];if(!valid[parent]||!(a.mask&~allowed[parent])){skip=true;break;}}
  if(skip)continue;
  int l=__builtin_ctz(a.guard);auto S=extend(rr[idx[a.guard^(1<<l)]],e,T[l]&OLD[e]);
  rr[z]=S;allowed[z]=allow(S);valid[z]=1;push(a,rr[z]);
 }
 return v;
}
long long centers=0,skips=0;
int threshold(Mask const&g,int target,int&source,U pending){
 U covered[128]{};int best=0;
 while(pending){int s=first(pending);U f=bit(s),seen=f;int d=0;while((f=step(f,g)&~seen)){seen|=f;d++;}centers++;if(d>best){best=d;source=s;}if(d>=target){source=s;return d;}
  int cap=target-1-d;U back=bit(s),bf=back;for(int t=0;t<cap;t++){bf=step(bf,g,true)&~back;if(!bf)break;back|=bf;}
  U cut=pending&seen&back;
  if(pop(seen)>=N-target)cut=pending&back;
  else{U q=pending&back&~cut;while(q){int x=first(q);q&=q-1;covered[x]|=seen;if(pop(covered[x])>=N-target||(covered[x]&bit(x)))cut|=bit(x);}}
  skips+=pop(cut)-1;pending&=~cut;
 }
 return best;
}
void init(int m){n=m;N=1<<n;full=N==128?~U(0):bit(N)-1;fill(T,T+14,0);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];}

long long leaf=0,branch=0,allcovered=0,sourcecovers=0,reuses=0,shadowpruned=0,shadowupdates=0;
struct Shadow{Reach R;U missing;int e;};
long long shadowqueries=0,partialchecks=0,deltaskips=0,deltasources=0,monotoneskips=0;
// Reachability closure from a single source after adding one row,
// treating the old closure as zero-cost macro arcs.
bool reachable_after_row(Reach const&R,int u,int v,int e,U mask){
 U seen=R[u],done=0;while(!(seen&bit(v))){
  U todo=seen&mask&~done;if(!todo)return false;done|=todo;
  while(todo){int x=first(todo);todo&=todo-1;seen|=R[x^(1<<(e/2))];}
 }return true;
}
bool redundant_shadow(Shadow const&sh,int e,U mask){
 U bad=sh.missing;while(bad){int u=first(bad);bad&=bad-1;int v=u^(1<<(sh.e/2));if(sh.R[u]&bit(v))continue;shadowqueries++;if(!reachable_after_row(sh.R,u,v,e,mask))return false;}
 return true;
}
struct Witness{int u,v;U fw,bw;};
struct PreparedShadow{Shadow const*sh;vector<Witness>w;};
vector<PreparedShadow> prepare(vector<Shadow>const&sh,int e){
 vector<PreparedShadow>r;for(auto const&s:sh){PreparedShadow z{&s,{}};U bad=s.missing;
  while(bad){int u=first(bad);bad&=bad-1;int v=u^(1<<(s.e/2));if(s.R[u]&bit(v))continue;
   U fw=s.R[u]&OLD[e],bw=0,m=OLD[e];while(m){int x=first(m);m&=m-1;if(s.R[x^(1<<(e/2))]&bit(v))bw|=bit(x);}
   z.w.push_back({u,v,fw,bw});}
  sort(z.w.begin(),z.w.end(),[](auto a,auto b){int x=pop(a.fw)*pop(a.bw),y=pop(b.fw)*pop(b.bw);return x<y;});r.push_back(move(z));
 }
 // Few deficits usually easiest to repair; try these shadows first.
 sort(r.begin(),r.end(),[](auto const&a,auto const&b){return a.w.size()<b.w.size();});return r;
}
long long preparedquick=0,preparedbfs=0;
bool redundant_prepared(PreparedShadow const&z,int e,U mask){
 for(auto w:z.w){shadowqueries++;if(!(w.fw&mask)||!(w.bw&mask)){preparedquick++;return false;}if(w.fw&w.bw&mask){preparedquick++;continue;}preparedbfs++;if(!reachable_after_row(z.sh->R,w.u,w.v,e,mask))return false;}
 return true;
}
// Bounded positive-search augmentation: a near-long graph may become
// longer by deleting guards outside the chosen free rows. Branch on
// removing all guards supporting an edge of one actual shortest path.
// Every strictly longer reachable subgraph must disable one such edge.
// A cap means heuristic only; no unrestricted negative inference.
long long nearseen=0,nearnodes=0,nearseeds=0,nearcap=200000;int nearbest=0;
unordered_set<string> near_cache;
bool seek_delete(Node const&A,int s,int g,int&budget){
 if(budget<=0||nearnodes>=nearcap)return false;
 string k=key(A);k.push_back(char(s));k.push_back(char(g));
 if(!near_cache.insert(k).second)return false;
 --budget;nearnodes++;auto M=masks(A);int D[128];distances(M,s,D);if(D[g]==255)return false;
 if(D[g]>nearbest){nearbest=D[g];cout<<"NEAR BEST "<<nearbest<<" goal "<<g<<" start "<<s<<" actions "<<counta(A)<<" nodes "<<nearnodes<<endl;}
 if(D[g]>=L){Node conv;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(A.a[e]>>p&1)add(conv,p^(s>>(p/2)&1),e^(s>>(e/2)&1));output(conv,g^s,D[g]);return true;}
 vector<pair<int,unsigned>>cuts;int v=g;
 while(v!=s){bool found=false;for(int i=0;i<n;i++){int u=v^(1<<i),e=2*i+(v>>i&1);if(D[u]+1==D[v]&&(M[e]&bit(u))){unsigned guards=0;for(int p=0;p<14;p++)if((A.a[e]>>p&1)&&(T[p]&bit(u)))guards|=1<<p;assert(guards);cuts.emplace_back(e,guards);v=u;found=true;break;}}assert(found);}
 sort(cuts.begin(),cuts.end());cuts.erase(unique(cuts.begin(),cuts.end()),cuts.end());
 vector<pair<int,Node>>children;for(auto[e,c]:cuts){Node B=A;B.a[e]&=~c;auto M2=masks(B);int P[128];distances(M2,s,P);if(P[g]!=255)children.push_back({P[g],B});}
 sort(children.begin(),children.end(),[](auto const&a,auto const&b){return a.first>b.first;});
 for(auto&[d,B]:children){if(seek_delete(B,s,g,budget))return true;if(budget<=0||nearnodes>=nearcap)break;}return false;
}
bool neartry(Node const&S,Mask const&Q,int start,int d){
 if(d<47||start<0||nearnodes>=nearcap)return false;nearseen++;int D[128];distances(Q,start,D);
 vector<int>gs;for(int g=0;g<N;g++)if(D[g]!=255&&D[g]>=47)gs.push_back(g);sort(gs.begin(),gs.end(),[&](int a,int b){return D[a]>D[b];});
 for(int g:gs){string k=key(S);k.push_back(char(start));k.push_back(char(g));if(near_cache.count(k))continue;nearseeds++;int budget=2000;if(seek_delete(S,start,g,budget))return true;if(nearnodes>=nearcap)break;}return false;
}
struct Solver{
 Node base;Mask M;Reach Rmax;vector<int> es;vector<vector<Row>> cat;
 int best=0,mode=1;bool found=false;vector<unordered_map<string,vector<Row>>> cache;unordered_map<string,vector<Delta>> deltacache;
 void report(Node const&S,Mask const&Q,int start){int D[128];int v=distances(Q,start,D);assert(v>=L);int g=0;while(D[g]!=v)g++;Node conv;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(S.a[e]>>p&1)add(conv,p^(start>>(p/2)&1),e^(start>>(e/2)&1));output(conv,g^start,v);found=true;}
 void rec(int d,Node const&S,Mask const&Q,Reach const&R,U pending,vector<Shadow> const&shadows={}){
  if(found)return;branch++;
  if(d==(int)es.size()){leaf++;int start=-1,val=threshold(Q,L,start,pending);best=max(best,val);if(val>=L)report(S,Q,start);else if(neartry(S,Q,start,val))found=true;return;}
  // Every possible completion is contained in the graph used to construct
  // Rmax. If its reachable target set already equals the partial graph's
  // and all distances from this source are short, no continuation can be long.
  if(mode==2||mode==4){
   U q=pending;while(q){int u=first(q);q&=q-1;if(R[u]!=Rmax[u])continue;int D[128],val=distances(Q,u,D);best=max(best,val);if(val>=L){report(S,Q,u);return;}pending&=~bit(u);sourcecovers++;}
   if(!pending){allcovered++;return;}
  }
  int e=es[d];
  if(mode>=8&&d+1==(int)es.size()){
   int start=-1,val=threshold(Q,L,start,pending);partialchecks++;best=max(best,val);if(val>=L){report(S,Q,start);return;}if(neartry(S,Q,start,val)){found=true;return;}
   auto key=sig(R);const vector<Delta>*v;vector<Delta>tmp;auto it=deltacache.find(key);
   if(it!=deltacache.end()){v=&it->second;reuses++;}
   else{tmp=minimal_delta(R,e,cat[d]);if(deltacache.size()<4096){it=deltacache.emplace(move(key),move(tmp)).first;v=&it->second;}else v=&tmp;}
   vector<U> forbidden;vector<PreparedShadow>prepared;if(mode>=10)prepared=prepare(shadows,e);
   for(auto a:*v){
    bool redundant=false;
    if(mode>=9){for(U m:forbidden)if((a.row.mask&m)==m){redundant=true;monotoneskips++;break;}}
    if(redundant){shadowpruned++;continue;}
    if(mode>=10){for(auto const&sh:prepared)if(redundant_prepared(sh,e,a.row.mask)){redundant=true;break;}}
    else for(auto const&sh:shadows)if(redundant_shadow(sh,e,a.row.mask)){redundant=true;break;}
    if(redundant){if(mode>=9)forbidden.push_back(a.row.mask);shadowpruned++;continue;}
    U q=pending&a.changed;deltasources+=pop(pending)-pop(q);if(!q){deltaskips++;continue;}
    auto newS=S;newS.a[e]=a.row.guard;auto newQ=Q;newQ[e]=a.row.mask;rec(d+1,newS,newQ,R,q);if(found)return;
   }
   return;
  }
  const vector<Row>*rows=&cat[d];vector<Row> temp;
  if(mode>=1&&d){
   auto sigR=sig(R);auto&c=cache[d];auto it=c.find(sigR);
   if(it!=c.end()){rows=&it->second;reuses++;}
   else{temp=mode>=3?minimal_fast2(R,e,cat[d]):minimal_fast(R,e,cat[d]);if(c.size()<4096){it=c.emplace(move(sigR),move(temp)).first;rows=&it->second;}else rows=&temp;}
  }
  vector<U> siblingbad;for(auto a:*rows){if(mode>=11){bool skip=false;for(U m:siblingbad)if((a.mask&m)==m){skip=true;break;}if(skip){shadowpruned++;monotoneskips++;continue;}}auto newS=S;newS.a[e]=a.guard;auto newQ=Q;newQ[e]=a.mask;
   if(mode>=5){
    bool last=d+1==(int)es.size();
    if(last&&mode==6){rec(d+1,newS,newQ,R,pending);if(found)return;continue;}
    if(last&&mode==7){bool redundant=false;for(auto const&sh:shadows)if(redundant_shadow(sh,e,a.mask)){redundant=true;break;}
      if(redundant){shadowpruned++;continue;}rec(d+1,newS,newQ,R,pending);if(found)return;continue;}
    auto next=extend(R,e,a.mask);vector<Shadow> ss;bool redundant=false;
    for(auto const&sh:shadows){auto z=extend(sh.R,e,a.mask);shadowupdates++;if(z==next){redundant=true;break;}if(!last)ss.push_back({move(z),sh.missing,sh.e});}
    if(redundant){if(mode>=11)siblingbad.push_back(a.mask);shadowpruned++;continue;}
    if(!last){
     for(int bits=a.guard;bits;bits&=bits-1){int l=__builtin_ctz((unsigned)bits);U m=0;for(int b=a.guard^(1<<l);b;b&=b-1)m|=T[__builtin_ctz((unsigned)b)];m&=OLD[e];ss.push_back({extend(R,e,m),a.mask&~m,e});}
    }
    rec(d+1,newS,newQ,next,pending,ss);
   }else if(d+1==(int)es.size())rec(d+1,newS,newQ,R,pending);
   else rec(d+1,newS,newQ,extend(R,e,a.mask),pending);
   if(found)return;
  }
 }
};
int main(int argc,char**argv){
 init(7);L=51;Node A;ifstream f(argv[1]);int p,e;while(f>>p>>e)add(A,p,e);
 int k=argc>2?atoi(argv[2]):3,begin=argc>3?atoi(argv[3]):0,end=argc>4?atoi(argv[4]):364,mode=argc>5?atoi(argv[5]):2,order=argc>6?atoi(argv[6]):0;
 if(k<1||k>5)return 2;vector<vector<int>>comb;for(int s=1;s<(1<<14);s++)if(__builtin_popcount((unsigned)s)==k){vector<int>es;for(int i=0;i<14;i++)if(s>>i&1)es.push_back(i);comb.push_back(es);}
 auto t0=chrono::steady_clock::now();long long raw=1;for(int i=0;i<k;i++)raw*=730;int best=0,done=0;
 for(int ix=begin;ix<min(end,(int)comb.size());ix++){
  Solver z;z.mode=mode;z.es=comb[ix];z.base=A;for(int e:z.es)z.base.a[e]=0;z.M=masks(z.base);auto R=reach(z.M);auto Mmax=z.M;for(int e:z.es)Mmax[e]=OLD[e];z.Rmax=reach(Mmax);
  vector<pair<int,vector<Row>>> entries;for(int e:z.es)entries.push_back({e,mode>=3?minimal_fast2(R,e,rows(e)):minimal_fast(R,e,rows(e))});
  sort(entries.begin(),entries.end(),[&](auto const&a,auto const&b){return order?a.second.size()>b.second.size():a.second.size()<b.second.size();});
  z.es.clear();for(auto&[e,c]:entries){z.es.push_back(e);z.cat.push_back(move(c));}z.cache.resize(k);
  long long lf=leaf,br=branch,ac=allcovered,sc=sourcecovers,ru=reuses,ce=centers,sk=skips;
  z.rec(0,z.base,z.M,R,full);
  if(z.found)return 0;best=max(best,z.best);done++;
  cout<<"TEMPLATE "<<ix<<" effects";for(int e:z.es)cout<<" "<<e;cout<<" minrows";for(auto&v:z.cat)cout<<" "<<v.size();cout<<" leaf "<<leaf-lf<<" branches "<<branch-br<<" covered_subtrees "<<allcovered-ac<<" sourcecovers "<<sourcecovers-sc<<" cachehits "<<reuses-ru<<" centers "<<centers-ce<<" skips "<<skips-sk<<" observed "<<z.best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"DONE templates "<<done<<" raw per template "<<raw<<" leaf "<<leaf<<" branches "<<branch<<" covered_subtrees "<<allcovered<<" sourcecovers "<<sourcecovers<<" cachehits "<<reuses<<" centers "<<centers<<" skips "<<skips<<" shadowpruned "<<shadowpruned<<" shadowupdates "<<shadowupdates<<" shadowqueries "<<shadowqueries<<" partialchecks "<<partialchecks<<" deltaskips "<<deltaskips<<" deltasources "<<deltasources<<" monotoneskips "<<monotoneskips<<" preparedquick "<<preparedquick<<" preparedbfs "<<preparedbfs<<" nearseen "<<nearseen<<" nearseeds "<<nearseeds<<" nearnodes "<<nearnodes<<" nearbest "<<nearbest<<" observed "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
