// Pilot for designated-low conditional budget; ordinary exact data external.
// Return YES/NO only by decision recurrence or certified ordinary bounds.
// UNKNOWN on limits. No Lean proof claim, no certificate exported yet.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
struct CState {P p; int mark=0; int b=0;};
int markW=1;
bool adjacentPossible(const P&p,int mark){return !mark || !(p.a[0]&p.b[1]);}
bool weightedSolved(const P&p,int mark){return p.solved();}
CState normalizeMarked(P p,int marks,int b) {
 U S=p.full();int kk=p.k;bool bothBelow=marks&&pc(p.a[0])>p.n-p.k&&pc(p.a[1])>p.n-p.k;
 bool bothAbove=marks&&pc(p.b[0])>=p.k&&pc(p.b[1])>=p.k;
 bool keepPair=marks&&!(bothBelow||bothAbove);
 for(int i=0;i<p.n;i++){
  if(keepPair&&i<2)continue;
  if(pc(p.a[i])>p.n-p.k){S^=bit(i);kk--;}
  else if(pc(p.b[i])>=p.k){S^=bit(i);}
 }
 if(S!=p.full())p=p.induced(S,kk);
 if(!keepPair&&p.k>p.n+1-p.k)p=p.dual();
 return {p,keepPair?3:0,b};
}
H chash(const CState&s){
 H h=s.mark==0?hashp(s.p):hashraw(s.p);
 if(s.mark){auto c=colors(s.p);H markHash=0;
  for(U z=s.mark;z;z&=z-1)markHash+=mix(c[low(z)]);
  h=mix(h^mix(markHash)^mix(pc(s.mark)));
 }
 return mix(h+mix(s.b+40));
}
bool sameC(const CState&a,const CState&b){
 if(a.b!=b.b||a.p.n!=b.p.n||a.p.k!=b.p.k||pc(a.mark)!=pc(b.mark))return false;
 if(!a.mark)return equiv(a.p,b.p);
 if(a.mark==b.mark&&a.p.a==b.p.a)return true;
 auto c=colors(a.p),d=colors(b.p);
 array<U,16>cand{};array<int,16>order{},map{};
 for(int i=0;i<a.p.n;i++){
  for(int j=0;j<b.p.n;j++)if(bool(a.mark&bit(i))==bool(b.mark&bit(j))&&c[i]==d[j]&&pc(a.p.a[i])==pc(b.p.a[j])&&pc(a.p.b[i])==pc(b.p.b[j]))cand[i]|=bit(j);
  if(!cand[i])return false; order[i]=i;
 }
 sort(order.begin(),order.begin()+a.p.n,[&](int i,int j){return pc(cand[i])<pc(cand[j]);});
 return isoRec(a.p,b.p,cand,order,map,0,0);
}
struct CNode;
struct CEdge{CNode*a,*b;int x,y;};
struct CNode{CState s;Num pn=1,dn=1;bool expanded=false,projected=false; vector<CEdge>edges;};
deque<CNode>cpool;unordered_map<H,vector<CNode*>> ctt;
long long cexpands=0,cvis=0,cyes=0,cno=0,chits=0,cmarkdeleted=0,cmarkstop=0,cmarkproj=0;bool cabort=false;
size_t clim=300000;chrono::steady_clock::time_point cdeadline;
// For a marked block fixed at one end, the remaining order is an ordinary
// selection problem. The skipped comparison charge applies only if the
// block had no known connection toward the answer.
int markerProjection(const CState&s) {
 if(!s.mark)return -1;
 const P&p=s.p;int best=-1;
 U S=p.full()^3;
 if(!(p.b[0]&S)&&!(p.b[1]&S)&&p.k>2){
  int v=known(p.induced(S,p.k-2));if(v>=0)best=max(best,v+int(!(p.a[1]&S)));
 }
 if(!(p.a[0]&S)&&!(p.a[1]&S)&&p.k<=p.n-2){
  int v=known(p.induced(S,p.k));if(v>=0)best=max(best,v+int(!(p.b[0]&S)));
 }
 return best;
}
int coloredStaticLB(const P&p,int mark,H*compat){
 if(!mark)return staticlb(p,compat);
 H C=0;int key=0;
 auto process=[&](U L,bool){
  U R=p.full()^L;U mins=0,maxs=0;
  for(U z=L;z;z&=z-1)if(!(p.a[low(z)]&L))maxs|=bit(low(z));
  for(U z=R;z;z&=z-1)if(!(p.b[low(z)]&R))mins|=bit(low(z));
  for(U z=mins;z;z&=z-1){int i=low(z);U Uu=R^bit(i);
   if((L&1)&&(Uu&2))continue;
   if(i==1&&!(maxs&1))continue;
   if(i==0&&!(mins&2)){
    // b is not minimal outside a, but a itself is in R, so it
    // always has a predecessor a there. Exclude only OTHER predecessors.
    if(p.b[1]&Uu)continue;
   }
   C++;int a=pc(maxs&~p.b[i]),b=pc((mins^bit(i))&~p.a[i]);key=max(key,a+b);
  }
 };
 visitIdealMasks(p,p.k-1,0,0,process);
 assert(C);if(compat)*compat=C;return max(key,int(bit_width(C-1)));
}
int ordinaryNeighborUpper(P p,int mark,int b){return upper(p);}
bool pairCut(const CState&s,int M){
 if(!s.mark)return false;
 const P&p=s.p;int budget=s.b;
 auto D=ideals(p,p.b,min(M,p.k-1)),Uu=ideals(p,p.a,min(M,p.n-p.k));
 for(int sz=2;sz<=M&&sz<p.n;sz++)for(int d=0;d<=sz;d++){
  int u=sz-d,nn=p.n-sz,kk=p.k-d;
  if(d>=int(D.size())||u>=int(Uu.size()))continue;
  int ub=table[nn][min(kk,nn+1-kk)-1];if(ub+sz<=budget)continue;
  for(U lo:D[d])for(U hi:Uu[u]){
   if(lo&hi)continue;
   if((lo&3)!=3&&(hi&3)!=3)continue;
   int c=0;
   for(U z=lo;z;z&=z-1)c+=!(p.a[low(z)]&~hi);
   for(U z=hi;z;z&=z-1)c+=!(p.b[low(z)]&~lo);
   if(ub+c<=budget)continue;
   int v=known(p.induced(p.full()&~(lo|hi),kk));
   if(v+c>budget)return true;
  }
 }
 return false;
}
CNode* cget(P p,int mark,int b){
 auto s=normalizeMarked(p,mark,b);p=s.p;mark=s.mark;b=s.b;
 auto h=chash(s);auto it=ctt.find(h);
 if(it!=ctt.end())for(auto n:it->second)if(sameC(s,n->s)){chits++;return n;}
 if(cpool.size()>=clim||chrono::steady_clock::now()>cdeadline){cabort=true;return nullptr;}
 cpool.push_back(CNode{s});auto n=&cpool.back();ctt[h].push_back(n);
 auto yes=[&](){n->pn=0;n->dn=INF;cyes++;};
 auto no=[&](){n->pn=INF;n->dn=0;cno++;};
 if(b<0){no();return n;}
 if(weightedSolved(p,mark)){yes();return n;}
 if(!b){no();return n;}
 int ub=ordinaryNeighborUpper(p,mark,b),lb=mark?-1:known(p);
 if(ub<=b){yes();return n;}
 if(lb>b){no();return n;}
 if(mark){
  int v=getenv("MARKED_DISABLE_MARKER_PROJ")?-1:markerProjection(s); if(v>b){cmarkproj++;no();return n;} lb=max(lb,v);
  if(lb==b)cmarkstop++;
 }else cmarkdeleted++;
 H comp=0;int st=coloredStaticLB(p,mark,&comp);lb=max(lb,st);
 if(lb>b){no();return n;}
 double pred=clamp(-1.076454-0.081455*p.n+1.780707*log2(double(comp)),double(lb),double(max(ub,lb)));
 double eta=clamp((b-pred-1.0)/0.2,-17.0,17.0);
 double prob=1.0/(1.0+exp(-eta));n->pn=Num(ceil(10.0/prob));n->dn=Num(ceil(10.0/(1-prob)));
 return n;
}
Num cp(const CEdge&e){return e.a==e.b?e.a->pn:sat(e.a->pn,e.b->pn);}
Num cd(const CEdge&e){return min(e.a->dn,e.b->dn);}
void crecalc(CNode*n){Num p=INF,d=0;for(auto&e:n->edges){p=min(p,cp(e));d=sat(d,cd(e));}n->pn=p;n->dn=d;}
// Tight projections with the designated key placed in a deleted lower
// ideal have budget b-1, not b. The explicit-one penalty applies to all
// extensions used in this adversary. All other first moves use the ordinary rule.
bool cexpand(CNode*n){
 auto[s,m,b]=n->s;
 array<U,16>allow{};
 if(!m)allow=tightMasks(s,b);else for(int i=0;i<s.n;i++)for(int j=i+1;j<s.n;j++)if(!((s.a[i]|s.b[i])&bit(j)))allow[i]|=bit(j);
 array<int,16>rep{};array<U,16>seen{};
 for(int i=0;i<s.n;i++){rep[i]=i;for(int j=0;j<i;j++)if(bool(m&bit(i))==bool(m&bit(j))&&s.a[i]==s.a[j]&&s.b[i]==s.b[j]){rep[i]=rep[j];break;}}
 for(int x=0;x<s.n;x++)for(int y=x+1;y<s.n;y++){
  if(!(allow[x]&bit(y)))continue;
  int i=min(rep[x],rep[y]),j=max(rep[x],rep[y]);if(seen[i]&bit(j))continue;seen[i]|=bit(j);
  P pa=s.child(x,y),pd=s.child(y,x);
  CNode*a=adjacentPossible(pa,m)?cget(pa,m,b-1):nullptr;
  if(cabort)return false;if(a&&a->dn==0)continue;
  CNode*d=adjacentPossible(pd,m)?cget(pd,m,b-1):nullptr;
  if(cabort)return false;if(d&&d->dn==0)continue;
  assert(a||d);if(!a)a=d;if(!d)d=a;
  bool dup=false;for(auto&e:n->edges)if((e.a==a&&e.b==d)||(e.a==d&&e.b==a)){dup=true;break;}
  if(!dup)n->edges.push_back({a,d,x,y});
 }
 n->expanded=true;cexpands++;crecalc(n);return true;
}
void cdfpn(CNode*n,Num phi,Num delta){
 if(cabort||!n->pn||!n->dn)return;cvis++;
 if(chrono::steady_clock::now()>cdeadline){cabort=true;return;}
 if(!n->projected){n->projected=true;if(getenv("MARKED_DISABLE_PROJ")==nullptr&&(!n->s.mark?proj(n->s.p,n->s.b,2):pairCut(n->s,4))){n->pn=INF;n->dn=0;return;}}
 if(!n->expanded&&!cexpand(n))return;
 crecalc(n);
 while(!cabort&&n->pn&&n->dn&&n->pn<phi&&n->dn<delta){
  Num first=INF,second=INF;int best=0;
  for(int i=0;i<int(n->edges.size());i++){Num p=cp(n->edges[i]);if(p<first){second=first;first=p;best=i;}else second=min(second,p);}
  auto e=n->edges[best];Num pth=min(phi,sat(second,1)),dth=subThreshold(delta,n->dn-cd(e));
  CNode *a=e.a,*d=e.b;if(a->dn>d->dn)swap(a,d);
  auto ap=a==d?pth:subThreshold(pth,d->pn),ad=a==d?dth:min(dth,sat(d->dn,1));
  if(ap<=a->pn||ad<=a->dn){cabort=true;break;}
  auto oldp=a->pn,oldd=a->dn;cdfpn(a,ap,ad);crecalc(n);
  if(!cabort&&oldp==a->pn&&oldd==a->dn){cabort=true;break;}
 }
}
// Independent raw labelled minimax audit.
map<array<U,16>,int> rawMemo;
int rawCost(const P&p,int m){
 auto it=rawMemo.find(p.a);if(it!=rawMemo.end())return it->second;
 if(weightedSolved(p,m))return rawMemo[p.a]=0;
 int v=100;
 for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++)if(!((p.a[x]|p.b[x])&bit(y)))
  {P a=p.child(x,y),b=p.child(y,x);int av=adjacentPossible(a,m)?rawCost(a,m):-1,bv=adjacentPossible(b,m)?rawCost(b,m):-1;assert(av>=0||bv>=0);v=min(v,1+max(av,bv));}
 return rawMemo[p.a]=v;
}
int caudit(){
 int cnt=0;
 for(int n=3;n<=6;n++)for(int k=1;k<=n;k++)for(int maskcase=0;maskcase<3;maskcase++){
  P p;p.n=n;p.k=k;p=p.child(0,1);
  if(maskcase==1)p=p.child(0,2);
  if(maskcase==2)p=p.child(1,2);
  int m=3;rawMemo.clear();int exact=rawCost(p,m);
  for(int b:{exact-1,exact}){
   cpool.clear();ctt.clear();cabort=false;clim=500000;cdeadline=chrono::steady_clock::now()+chrono::seconds(10);
   auto r=cget(p,m,b);cdfpn(r,INF,INF);
   if((b==exact&&r->pn!=0)||(b<exact&&r->dn!=0)){cerr<<"audit mismatch "<<n<<" "<<k<<" "<<maskcase<<" "<<b<<" exact "<<exact<<" pn "<<r->pn<<" dn "<<r->dn<<endl;return 2;}
   cnt++;
  }
 }
 cout<<"independent raw weighted audit "<<cnt<<" passed"<<endl;return 0;
}
struct YesRow{CNode*n;int x=-1,y=-1,a=-1,b=-1;};
unordered_map<CNode*,int> yesId; vector<YesRow> yesRows;
int extractCYes(CNode*n){
 auto it=yesId.find(n);if(it!=yesId.end())return it->second;
 assert(n->pn==0);
 int i=yesRows.size();yesId[n]=i;yesRows.push_back({n});
 for(auto&e:n->edges)if(e.a->pn==0&&e.b->pn==0){
  int a=extractCYes(e.a),b=extractCYes(e.b);
  yesRows[i]={n,e.x,e.y,a,b};return i;
 }
 assert(!n->expanded);return i;
}
void writeCYes(CNode*n,const char*fn){
 int root=extractCYes(n);ofstream f(fn);assert(f);
 f<<"{\"root\":"<<root<<",\"weight\":"<<markW<<",\"nodes\":[";
 for(int i=0;i<int(yesRows.size());i++){
  auto r=yesRows[i];auto s=r.n->s;if(i)f<<",";
  f<<"{\"P\":[";
  for(int j=0;j<s.p.n;j++){if(j)f<<",";f<<s.p.a[j];}
  f<<"],\"k\":"<<s.p.k<<",\"mark\":"<<s.mark<<",\"b\":"<<s.b;
  if(r.x>=0)f<<",\"pair\":["<<r.x<<","<<r.y<<"],\"children\":["<<r.a<<","<<r.b<<"]";
  f<<"}";
 }
 f<<"]}\n";cout<<"yes certificate nodes "<<yesRows.size()<<endl;
}
int main(int argc,char**argv){
 load("oracle.bin");loadSym();loadUpper();loadBack();loadForward();usetight=getenv("MARKED_DISABLE_TIGHT")==nullptr;
 if(argc>1&&string(argv[1])=="audit")return caudit();
 clim=argc>1?stoull(argv[1]):300000;int sec=argc>2?stoi(argv[2]):90;
 P p;p.n=argc>3?stoi(argv[3]):15;p.k=argc>4?stoi(argv[4]):8;int b=argc>5?stoi(argv[5]):26,m=1;
 if(argc>6){for(int i=0;i<stoi(argv[6]);i++)p=p.child(2*i,2*i+1);b-=stoi(argv[6]);}
 if(argc>7)m=stoi(argv[7]);if(argc>8)markW=stoi(argv[8]);
 if(m==3&&!(p.a[0]&2))p=p.child(0,1);
 cdeadline=chrono::steady_clock::now()+chrono::seconds(sec);
 auto n=cget(p,m,b);assert(n);cdfpn(n,INF,INF);
 cout<<"marked pilot n="<<p.n<<" k="<<p.k<<" mask="<<m<<" weight="<<markW<<" b="<<b<<" result "<<(n->pn==0?"YES":n->dn==0?"NO":"UNKNOWN")<<" pn "<<n->pn<<" dn "<<n->dn<<" nodes "<<cpool.size()<<" exp "<<cexpands<<" visits "<<cvis<<" hits "<<chits<<" yes "<<cyes<<" no "<<cno<<" markerProjected "<<cmarkproj<<" markerDischargedKnown "<<cmarkdeleted<<" markerOrdinaryTight "<<cmarkstop<<endl;
 if(n->pn==0)if(const char* fn=getenv("MARKED_YES"))writeCYes(n,fn);
}
