// Depth-first proof-number search for the exact selection decision game.
// OR over legal next comparisons, AND over two outcomes. A zero proof
// or disproof number is derived only from certified terminal bounds or
// logical propagation, not a heuristic. Memory and wall time bounded.
#define main lower_search_main
#include "fast_search_proved.cpp"
#undef main
#include <deque>
#include <limits>
#include <cmath>
struct UpperRec {P p;int v;};
unordered_map<H,vector<UpperRec>> upperDb;
vector<UpperRec> upperRows[17][9];
void loadUpper(){ifstream f("upper-oracle.bin",ios::binary);assert(f);char s[35];int n=0;while(f.read(s,35)){P p;p.n=(unsigned char)s[0];p.k=(unsigned char)s[1];int v=(unsigned char)s[2];for(int i=0;i<p.n;i++)p.a[i]=(unsigned char)s[3+2*i]|((unsigned char)s[4+2*i]<<8);p.transpose();upperDb[hashp(p)].push_back({p,v});upperRows[p.n][p.k].push_back({p,v});n++;}cerr<<"upper contracts "<<n<<"\n";}
void loadBack(){const char* fn=getenv("SELECTION_UPPER");ifstream f(fn?fn:"backward-upper.bin",ios::binary);assert(f);char s[35];int n=0;while(f.read(s,35)){P p;p.n=(unsigned char)s[0];p.k=(unsigned char)s[1];int v=(unsigned char)s[2];for(int i=0;i<p.n;i++)p.a[i]=(unsigned char)s[3+2*i]|((unsigned char)s[4+2*i]<<8);p.transpose();upperDb[hashp(p)].push_back({p,v});n++;}cerr<<"verified backward upper contracts "<<n<<"\n";}
int upperReduced(const P&p,H ph=0,bool has=false){if(p.solved())return 0;int e=extreme(p);if(e>=0)return e;if(p.n<=12&&p.n<=maxKnownN){int v=knownExactReduced(p,ph,has);if(v>=0)return v;}int best=p.n<16?table[p.n][p.k-1]:(p.k==8?29:(p.k==7?28:p.n*(p.n-1)/2));auto it=upperDb.find(has?ph:hashp(p));if(it!=upperDb.end())for(auto &r:it->second)if(equiv(p,r.p))best=min(best,r.v);return best;}
int upper(P p){return upperReduced(p.reduced());}
// Q -> P is a one-way order embedding (bijection), establishing
// that a verified Q algorithm is also correct on the stronger P state.
bool embrec(const P&q,const P&p,U left,array<U,16>c){
 if(!left)return true;
 U uni=0;int i=-1,best=100;
 for(U z=left;z;z&=z-1){int x=low(z);uni|=c[x];int k=pc(c[x])*32-pc(q.a[x]|q.b[x]);if(k<best){i=x;best=k;}}
 if(pc(uni)<pc(left)||i<0)return false;
 U rest=left^bit(i);
 for(U z=c[i];z;z&=z-1){int j=low(z);auto next=c;bool ok=true;
  for(U w=rest;w;w&=w-1){int x=low(w);next[x]&=~bit(j);if(q.a[i]&bit(x))next[x]&=p.a[j];if(q.b[i]&bit(x))next[x]&=p.b[j];if(!next[x]){ok=false;break;}}
  if(ok&&embrec(q,p,rest,next))return true;
 }
 return false;
}
bool embeds(const P&q,const P&p){
 if(q.n!=p.n||q.k!=p.k)return false;
 array<U,16>c{};
 for(int i=0;i<q.n;i++){for(int j=0;j<p.n;j++)if(pc(q.a[i])<=pc(p.a[j])&&pc(q.b[i])<=pc(p.b[j]))c[i]|=bit(j);if(!c[i])return false;}
 return embrec(q,p,q.full(),c);
}
long long covers=0,coverQueries=0;bool usecovers=true;
bool upperCover(const P&p,int b){
 if(!usecovers||p.n<=12)return false;
 int edges=0;for(int i=0;i<p.n;i++)edges+=pc(p.a[i]);coverQueries++;
 for(auto&r:upperRows[p.n][p.k]){
  if(r.v>b)continue;
  int e=0;for(int i=0;i<p.n;i++)e+=pc(r.p.a[i]);if(e>edges)continue;
  if(embeds(r.p,p)||(p.n+1==2*p.k&&embeds(r.p,p.dual()))){covers++;return true;}
 }
 return false;
}
using Num=uint64_t;
constexpr Num INF=1ULL<<55;
Num sat(Num a,Num b){return a>=INF-b?INF:a+b;}
Num subThreshold(Num a,Num b){return a>=INF?INF:a-b;}
struct Node;
struct Edge{Node*a;Node*b;int x,y;};
struct Node{P p;int budget;Num pn=1,dn=1;bool expanded=false,projectionChecked=false;vector<Edge>edges;};
deque<Node>pool;unordered_map<H,vector<Node*>>tt;
unordered_map<Node*,Edge> compactYes;bool compactSolved=false;long long compactNodes=0,compactBytes=0;
struct CompactGuard{Node*n;~CompactGuard(){
 if(!compactSolved||!n->expanded||(n->pn&&n->dn)||n->edges.empty())return;
 if(n->pn==0){for(auto&e:n->edges)if(e.a->pn==0&&e.b->pn==0){compactYes[n]=e;break;}assert(compactYes.count(n));}
 compactNodes++;compactBytes+=n->edges.capacity()*sizeof(Edge);vector<Edge>().swap(n->edges);
}};
long long expansion=0,visits=0,ttHits=0,termYes=0,termNo=0;size_t poolLimit=200000;
bool abortSearch=false,usemodel=true,weakAND=false,reuseHash=false;chrono::steady_clock::time_point deadline;
Node* getNode(P p,int b){
 p=p.reduced();H ph=hashp(p),h=mix(ph+mix(uint64_t(b+40)));auto it=tt.find(h);
 if(it!=tt.end())for(Node*n:it->second)if(n->budget==b&&equiv(n->p,p)){ttHits++;return n;}
 if(pool.size()>=poolLimit||(pool.size()%500==0&&chrono::steady_clock::now()>deadline)){abortSearch=true;return nullptr;}
 pool.push_back(Node{p,b,1,1,false,false,{}});Node*n=&pool.back();tt[h].push_back(n);
 if(b<0){n->pn=INF;n->dn=0;termNo++;return n;}
 if(p.solved()){n->pn=0;n->dn=INF;termYes++;return n;}
 int ub=reuseHash?upperReduced(p,ph,true):upper(p),lb=reuseHash?knownFromReduced(p,ph,true):known(p);
 if(ub<=b){n->pn=0;n->dn=INF;termYes++;return n;}
 if(lb>b){n->pn=INF;n->dn=0;termNo++;return n;}
 H compat=0,phi=0;int st=staticlb(p,&compat,&phi);lb=max(lb,st);
 if(lb>b){n->pn=INF;n->dn=0;termNo++;return n;}
 // Positive numbers are priorities only; never infer status from them.
 if(usemodel){
  // Cremer (CC BY 4.0), code/core/src/dfpn.rs Heur::Cs, coefficients
  // CS_W fitted to published exact data; used only as search priority.
  double pred=-1.076454-0.081455*p.n+1.780707*log2(double(compat));
  if(getenv("SELECTION_LEARNED_HEURISTIC")){
   int edges=0,mins=0,maxs=0,maxdeg=0,d2=0;
   for(int i=0;i<p.n;i++){int d=pc(p.a[i]|p.b[i]);maxdeg=max(maxdeg,d);d2+=d*d;edges+=pc(p.a[i]);mins+=!p.b[i];maxs+=!p.a[i];}
   // fit_selection_heuristic.py, whole n=12 held out; priorities only.
   pred=-0.9458016266+0.0950256255*p.n+0.1911542083*p.k+0.3763946691*log2(double(compat))+0.6986607373*log2(double(phi))+0.0687486047*st-0.2839529619*double(edges)/p.n+0.0390851469*mins+0.0563274702*maxs+0.0199588804*maxdeg-0.0407206130*double(d2)/p.n;
  }
  pred=max(double(lb),min(pred,double(ub)));
  double eta=clamp((b-pred-1.0)/0.2,-17.0,17.0);
  double prob=1.0/(1.0+exp(-eta));
  n->pn=Num(ceil(10.0/prob));n->dn=Num(ceil(10.0/(1.0-prob)));
 }else{n->pn=1u<<min(5,max(0,ub-b-1));n->dn=1u<<min(5,max(0,b-lb));}
 return n;
}
Num ep(const Edge&e){return sat(e.a->pn,e.b->pn);}
Num ed(const Edge&e){return min(e.a->dn,e.b->dn);}
void refresh(Node*n){
 if(!n->expanded)return;
 Num p=INF,d=0;
 for(auto&e:n->edges){p=min(p,ep(e));d=sat(d,ed(e));}
 n->pn=p;n->dn=d;
}
// Tight-cut first-move pruning: see TIGHT_CUTS.md, follows from
// distinct skipped comparison witnesses. Only enabled with explicit flag.
struct TightReason{int D=0,U=0,c=0,v=0,kind=0,dir=0,h=0;};
bool usetight=true;long long tightCuts=0,tightForbidden=0;
array<U,16> tightMasks(const P&p,int budget,array<TightReason,256>*reasons=nullptr){
 array<U,16> allowed{};
 for(int i=0;i<p.n;i++)for(int j=i+1;j<p.n;j++)if(!((p.a[i]|p.b[i])&bit(j)))allowed[i]|=bit(j);
 if(!usetight)return allowed;
 int M=getenv("SELECTION_TIGHT_M")?atoi(getenv("SELECTION_TIGHT_M")):2;auto D=ideals(p,p.b,min(M,p.k-1));auto Uu=ideals(p,p.a,min(M,p.n-p.k));
 for(int s=1;s<=M&&s<p.n;s++)for(int d=0;d<=s;d++){
  int u=s-d,nn=p.n-s,kk=p.k-d;
  if(d>=int(D.size())||u>=int(Uu.size()))continue;
  int ub=table[nn][min(kk,nn+1-kk)-1];
  if(ub+s<budget)continue;
  for(U lo:D[d])for(U hi:Uu[u]){
   if(lo&hi)continue;U X=0,Y=0;
   for(U z=lo;z;z&=z-1)if(!(p.a[low(z)]&~hi))X|=bit(low(z));
   for(U z=hi;z;z&=z-1)if(!(p.b[low(z)]&~lo))Y|=bit(low(z));
   int c=pc(X)+pc(Y);if(ub+c<budget)continue;
   U S=p.full()&~(lo|hi);P Q=p.induced(S,kk);int v=known(Q);
   if(v<0||v+c!=budget)continue;
   tightCuts++;array<int,16>index{};int j0=0;for(U z=S;z;z&=z-1)index[low(z)]=j0++;
   for(int i=0;i<p.n;i++)for(U z=allowed[i];z;z&=z-1){
    int j=low(z);U m=bit(i)|bit(j);bool no=false;int kind=1,dir=0,h=0;
    if((m&S)==m){kind=0;int x=index[i],y=index[j];int va=known(Q.child(x,y));if(va>v-1){no=true;h=va;}else{int vb=known(Q.child(y,x));if(vb>v-1){no=true;dir=1;h=vb;}}}
    else if((m&lo)==m)no=(m&X)!=m;
    else if((m&hi)==m)no=(m&Y)!=m;
    else if((m&lo)&&(m&hi))no=true;
    else if(m&lo)no=!(m&X);
    else if(m&hi)no=!(m&Y);
    if(no){allowed[i]&=~bit(j);tightForbidden++;if(reasons)(*reasons)[16*i+j]={lo,hi,c,v,kind,dir,h};}
   }
  }
 }
 return allowed;
}
bool orbitPrune=true;long long orbitSkipped=0,orbitChildProbes=0;
// Equal predecessor AND successor masks imply a transposition automorphism.
// One pair per unordered pair of twin classes suffices.
bool expand(Node*n){
 if(n->expanded)return true;
 if(chrono::steady_clock::now()>deadline){abortSearch=true;return false;}
 if(++expansion%100==0){
  if(expansion%100==0)cerr<<"expansions "<<expansion<<" nodes "<<pool.size()<<" yes "<<termYes<<" no "<<termNo<<"\n";
 }
 const P&p=n->p;auto allowed=tightMasks(p,n->budget);
 array<int,16> rep{};array<U,16> seenPair{};
 for(int i=0;i<p.n;i++){rep[i]=i;for(int j=0;j<i;j++)if(p.a[i]==p.a[j]&&p.b[i]==p.b[j]){rep[i]=rep[j];break;}}
 for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++){
  if(!(allowed[x]&bit(y)))continue;
  if(orbitPrune){int i=min(rep[x],rep[y]),j=max(rep[x],rep[y]);if(seenPair[i]&bit(j)){orbitSkipped++;continue;}seenPair[i]|=bit(j);}
  orbitChildProbes++;
  Node*a=getNode(p.child(x,y),n->budget-1);if(!a)return false;
  if(a->dn==0)continue; // permanently refuted move, contributes zero disproof
  Node*b=getNode(p.child(y,x),n->budget-1);if(!b)return false;
  if(b->dn==0)continue;
  if(a==b){ // equivalent outcomes share one proof/disproof subgoal
    // The logical AND of identical outcomes is just the child.
    // Keep a duplicate pointer but use dedicated pair arithmetic below.
  }
  bool dup=false;for(auto&e:n->edges)if((e.a==a&&e.b==b)||(e.a==b&&e.b==a)){dup=true;break;}
  if(!dup)n->edges.push_back({a,b,x,y});
 }
 n->expanded=true;refresh(n);return true;
}
// For equivalent children, count the shared proof obligation once.
Num pairP(const Edge&e){
 if(e.a==e.b)return e.a->pn;
 if(!weakAND)return ep(e);
 if(e.a->dn==0||e.b->dn==0)return INF;
 if(e.a->pn==0)return e.b->pn;
 if(e.b->pn==0)return e.a->pn;
 return sat(max(e.a->pn,e.b->pn),1);
}
Num pairD(const Edge&e){return ed(e);}
void recalc(Node*n){
 if(!n->expanded)return;
 Num p=INF,d=0;
 for(auto&e:n->edges){p=min(p,pairP(e));d=sat(d,pairD(e));}
 n->pn=p;n->dn=d;
}
void dfpn(Node*n,Num phi,Num delta){
 if(abortSearch||n->pn==0||n->dn==0)return;
 CompactGuard cg{n};
 visits++;
 if(chrono::steady_clock::now()>deadline){abortSearch=true;return;}
 if(!n->projectionChecked){n->projectionChecked=true;if(useproj&&proj(n->p,n->budget,maxremove)){n->pn=INF;n->dn=0;termNo++;return;}}
 if(!expand(n))return;
 recalc(n);
 while(!abortSearch&&n->pn<phi&&n->dn<delta&&n->pn&&n->dn){
  if(visits%1024==0&&chrono::steady_clock::now()>deadline){abortSearch=true;break;}
  size_t best=0;Num first=INF,second=INF;
  for(size_t i=0;i<n->edges.size();i++){Num p=pairP(n->edges[i]);if(p<first){second=first;first=p;best=i;}else second=min(second,p);}
  Edge e=n->edges[best];Num cp=pairP(e),cd=pairD(e);
  Num pth=min(phi,sat(second,1)),dth=subThreshold(delta,n->dn-cd);
  Node*ch=e.a,*other=e.b;
  if(ch->dn>other->dn)swap(ch,other);
  Num childP=e.a==e.b?pth:(weakAND?(other->pn==0?pth:subThreshold(pth,1)):subThreshold(pth,other->pn));
  Num childD=e.a==e.b?dth:min(dth,sat(other->dn,1));
  if(childP<=ch->pn||childD<=ch->dn){cerr<<"threshold stall "<<childP<<" "<<ch->pn<<" "<<childD<<" "<<ch->dn<<"\n";abortSearch=true;break;}
  Num oldp=ch->pn,oldd=ch->dn;
  dfpn(ch,childP,childD);recalc(n);
  if(!abortSearch&&ch->pn==oldp&&ch->dn==oldd){cerr<<"no proof-number progress\n";abortSearch=true;}
 }
}
// Emit a compact proof of an affirmative result using certified upper
// leaves and explicit comparison joins. Independent Python checker
// verifies every transition and external upper lookup, not proof numbers.
struct ProofRow{Node*n;int x,y,a,b;};
vector<ProofRow> proof;unordered_map<Node*,int> proofIds;
int extractProof(Node*n){
 auto it=proofIds.find(n);if(it!=proofIds.end())return it->second;
 assert(n->pn==0);int id=proof.size();proofIds[n]=id;proof.push_back({n,-1,-1,-1,-1});
 if(n->expanded){
  auto saved=compactYes.find(n);if(saved!=compactYes.end()){auto e=saved->second;int a=extractProof(e.a),b=extractProof(e.b);proof[id]={n,e.x,e.y,a,b};return id;}
  for(auto&e:n->edges)if(e.a->pn==0&&e.b->pn==0){
   int a=extractProof(e.a),b=extractProof(e.b);
   proof[id]={n,e.x,e.y,a,b};return id;
  }
 }
 assert(upper(n->p)<=n->budget);
 return id;
}
void saveProofBatch(const vector<Node*>& targets,const char*fn){
 proof.clear();proofIds.clear();vector<int>roots;for(Node*n:targets)roots.push_back(extractProof(n));
 ofstream f(fn);assert(f);f<<"{\"root\":"<<(roots.empty()?-1:roots[0])<<",\"roots\":[";
 for(size_t i=0;i<roots.size();i++){if(i)f<<",";f<<roots[i];}f<<"],\"nodes\":[";
 for(size_t i=0;i<proof.size();i++){auto&r=proof[i];if(i)f<<",";f<<"{\"P\":[";
  for(int j=0;j<r.n->p.n;j++){if(j)f<<",";f<<r.n->p.a[j];}
  f<<"],\"k\":"<<r.n->p.k<<",\"b\":"<<r.n->budget;
  if(r.x>=0)f<<",\"pair\":["<<r.x<<","<<r.y<<"],\"children\":["<<r.a<<","<<r.b<<"]";
  f<<"}";
 }
 f<<"]}\n";cout<<"proof nodes "<<proof.size()<<" roots "<<roots.size()<<" file saved"<<endl;
}
void saveProof(Node*n,const char*fn){saveProofBatch({n},fn);}
void checkpointYes(const char*fn){
 vector<Node*> targets;
 for(auto &n:pool)if(n.pn==0&&n.expanded&&n.p.n>=13&&n.budget>=7&&upper(n.p)>n.budget)targets.push_back(&n);
 sort(targets.begin(),targets.end(),[](Node*a,Node*b){if(a->budget!=b->budget)return a->budget>b->budget;return a->p.n>b->p.n;});
 if(targets.size()>2000)targets.resize(2000);
 if(targets.empty()){cout<<"No new large upper checkpoint targets"<<endl;return;}
 saveProofBatch(targets,fn);
}
struct NoMove{int x,y,direction,child;TightReason w{};};struct NoRow{Node*n;vector<NoMove>moves;};
vector<NoRow> noProof;unordered_map<Node*,int> noIds;
Node* findNode(P p,int b){p=p.reduced();H h=mix(hashp(p)+mix(uint64_t(b+40)));auto it=tt.find(h);if(it!=tt.end())for(auto*n:it->second)if(n->budget==b&&equiv(n->p,p))return n;return nullptr;}
int extractNo(Node*n){
 auto it=noIds.find(n);if(it!=noIds.end())return it->second;
 assert(n->dn==0);int id=noProof.size();noIds[n]=id;noProof.push_back({n,{}});
 if(!n->expanded)return id;
 array<TightReason,256> reasons{};auto allowed=tightMasks(n->p,n->budget,&reasons);
 const P&p=n->p;
 for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++){
  if((p.a[x]|p.b[x])&bit(y))continue;
  if(!(allowed[x]&bit(y))){noProof[id].moves.push_back({x,y,-1,-1,reasons[16*x+y]});continue;}
  Node*A=findNode(p.child(x,y),n->budget-1);Node*B=findNode(p.child(y,x),n->budget-1);
  if(A&&A->dn==0){int z=extractNo(A);noProof[id].moves.push_back({x,y,0,z});}
  else if(B&&B->dn==0){int z=extractNo(B);noProof[id].moves.push_back({x,y,1,z});}
  else {cerr<<"incomplete NO proof extraction"<<endl;abort();}
 }
 return id;
}
void saveNoBatch(const vector<Node*>& targets,const char*fn){
 noProof.clear();noIds.clear();vector<int>roots;for(Node*n:targets)roots.push_back(extractNo(n));
 ofstream f(fn);assert(f);f<<"{\"root\":"<<(roots.empty()?-1:roots[0])<<",\"roots\":[";
 for(size_t i=0;i<roots.size();i++){if(i)f<<",";f<<roots[i];}f<<"],\"nodes\":[";
 for(size_t i=0;i<noProof.size();i++){auto&r=noProof[i];if(i)f<<",";f<<"{\"P\":[";
  for(int j=0;j<r.n->p.n;j++){if(j)f<<",";f<<r.n->p.a[j];}
  f<<"],\"k\":"<<r.n->p.k<<",\"b\":"<<r.n->budget;
  if(!r.n->expanded){
  int b=r.n->budget;const P&p=r.n->p;
  if(b<0)f<<",\"terminal\":[\"budget\"]";
  else if(known(p)>b)f<<",\"terminal\":[\"known\","<<known(p)<<"]";
  else if(staticlb(p)>b)f<<",\"terminal\":[\"static\","<<staticlb(p)<<"]";
  else{ProjWitness w;if(proj(p,b,maxremove,&w))f<<",\"terminal\":[\"projection\","<<w.D<<","<<w.U<<","<<w.c<<","<<w.v<<"]";else f<<",\"terminal\":true";}
 }
  else {f<<",\"rejects\":[";for(size_t j=0;j<r.moves.size();j++){auto&m=r.moves[j];if(j)f<<",";f<<"["<<m.x<<","<<m.y<<","<<m.direction<<","<<m.child;if(m.direction==-1){auto&w=m.w;f<<","<<w.D<<","<<w.U<<","<<w.c<<","<<w.v<<","<<w.kind<<","<<w.dir<<","<<w.h;}f<<"]";}f<<"]";}
  f<<"}";
 }
 f<<"]}\n";cout<<"NO proof nodes "<<noProof.size()<<" roots "<<roots.size()<<" file saved"<<endl;
}
void saveNoProof(Node*n,const char*fn){saveNoBatch({n},fn);}
void checkpointNo(const char*fn){
 vector<Node*> targets;
 for(auto &n:pool)if(n.dn==0&&n.p.n>=13&&n.budget>=7&&known(n.p)<=n.budget)targets.push_back(&n);
 sort(targets.begin(),targets.end(),[](Node*a,Node*b){if(a->budget!=b->budget)return a->budget>b->budget;return a->p.n>b->p.n;});
 if(targets.size()>2000)targets.resize(2000);
 if(targets.empty()){cout<<"No new large refutation checkpoint targets"<<endl;return;}
 saveNoBatch(targets,fn);
}
int audit(){
 weakAND=getenv("SELECTION_WEAK_AND")!=nullptr;
 oracle.clear();upperDb.clear();sym.clear();forwardDb.clear();useforward=false;usesym=false;
 for(auto&byN:upperRows)for(auto&byK:byN)byK.clear();
 ifstream f("small-test.bin",ios::binary);assert(f);char buf[35];int checks=0,decided=0,unknown=0;
 while(f.read(buf,35)){P p;p.n=(unsigned char)buf[0];p.k=(unsigned char)buf[1];int exact=(unsigned char)buf[2];for(int i=0;i<p.n;i++)p.a[i]=(unsigned char)buf[3+2*i]|((unsigned char)buf[4+2*i]<<8);p.transpose();
  for(int b:{exact-1,exact}){
   pool.clear();tt.clear();compactYes.clear();abortSearch=false;poolLimit=30000;expansion=visits=ttHits=termYes=termNo=0;
   deadline=chrono::steady_clock::now()+chrono::seconds(5);Node*n=getNode(p,b);dfpn(n,INF,INF);
   checks++;if(n->pn==0||n->dn==0){decided++;if((n->pn==0)!=(b>=exact)){cerr<<"WRONG AUDIT n "<<p.n<<" k "<<p.k<<" exact "<<exact<<" b "<<b<<endl;return 2;}}else unknown++;
  }
 }
 cout<<"independent audit excluding exact oracle: "<<checks<<" tests "<<decided<<" decided "<<unknown<<" unknown; no false result"<<endl;
 return 0;
}
#ifndef DFPN_LIBRARY
int main(int argc,char**argv){
 load("oracle.bin");loadSym();loadUpper();loadBack();loadForward();
 string mode=argc>1?argv[1]:"quarter";orbitPrune=getenv("SELECTION_NO_ORBIT")==nullptr;compactSolved=getenv("SELECTION_COMPACT")!=nullptr;scanAllMasks=getenv("SELECTION_SCAN_ALL_MASKS")!=nullptr;useIdealMasks=getenv("SELECTION_IDEAL_MASKS")!=nullptr;adaptiveIdealMasks=getenv("SELECTION_ADAPTIVE_IDEALS")!=nullptr;reuseHash=getenv("SELECTION_REUSE_HASH")!=nullptr;if(mode=="audit")return audit();if(argc>2)poolLimit=stoull(argv[2]);int sec=argc>3?stoi(argv[3]):120;if(argc>4)usetight=stoi(argv[4])!=0;if(argc>5)usemodel=stoi(argv[5])!=0;if(argc>6)weakAND=stoi(argv[6])!=0;
 P p;int b;
 if(mode=="case"){const char*fn=getenv("SELECTION_CASE");assert(fn);ifstream f(fn);assert(f);f>>p.n>>p.k>>b;for(int i=0;i<p.n;i++){unsigned a;f>>a;p.a[i]=U(a);}p.transpose();}
 else if(mode=="quarter"){p.n=16;p.k=8;b=16;for(int i=0;i<4;i++){int w=4*i;p=p.child(w,w+1).child(w+2,w+3).child(w,w+2);}}
 else if(mode=="root"){p.n=16;p.k=8;b=28;}
 else if(mode=="chain"){p=runner(true).reduced();b=13;}
 else{p=runner(false).reduced();b=13;}
 auto start=chrono::steady_clock::now();deadline=start+chrono::seconds(sec);
 Node*n=getNode(p,b);assert(n);dfpn(n,INF,INF);
 cout<<mode<<" pn "<<n->pn<<" dn "<<n->dn<<" result "<<(n->pn==0?"YES":n->dn==0?"NO":"UNKNOWN")<<" nodes "<<pool.size()<<" expansions "<<expansion<<" visits "<<visits<<" hits "<<ttHits<<" yes "<<termYes<<" no "<<termNo<<" tight cuts "<<tightCuts<<" forbidden "<<tightForbidden<<" compact nodes "<<compactNodes<<" freed edge bytes "<<compactBytes<<" checkpoint hits "<<checkpointHits<<" twin skipped "<<orbitSkipped<<" representative pairs "<<orbitChildProbes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 struct rusage ru{};getrusage(RUSAGE_SELF,&ru);cout<<"peak_rss_KiB "<<ru.ru_maxrss<<endl;
 if(n->pn==0){const char*fn=getenv("SELECTION_PROOF");if(fn)saveProof(n,fn);}
 if(n->dn==0){const char*fn=getenv("SELECTION_NO_PROOF");if(fn)saveNoProof(n,fn);}
 if(const char*fn=getenv("SELECTION_CHECKPOINT_NO"))checkpointNo(fn);
 if(const char*fn=getenv("SELECTION_CHECKPOINT_YES"))checkpointYes(fn);
}

#endif
