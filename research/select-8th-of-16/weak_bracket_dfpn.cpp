// Pilot for designated-low conditional budget; ordinary exact data external.
// Return YES/NO only by decision recurrence or certified ordinary bounds.
// UNKNOWN on limits. No Lean proof claim, no certificate exported yet.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
struct CState {P p; int mark=0; int b=0;};
int markW=1;
// bits 0..15: designated b must be strictly below answer;
// bits 16..31: designated r must be at or above answer.
// A violation of EITHER condition costs ONE unit, never two.
int role(int marks,int i){return ((uint32_t(marks)>>i)&1)+2*((uint32_t(marks)>>(16+i))&1);}
int mcount(int m){return popcount(uint32_t(m));}
int penalty(const P&p,int marks,int answer){
 if(!marks)return 0;
 U L=p.b[answer],A=p.a[answer],B=U(marks),R=U(uint32_t(marks)>>16);
 return (R&L)||((B&A)&&(R&A));
}
CState normalizeMarked(P p,int marks,int b) {
 // Keep both marked vertices while their joint predicate is unresolved.
 // Remove all ordinary certified irrelevant keys; once the predicate is
 // forced, discharge it exactly once and revert to ordinary selection.
 if(marks){
  int x=low(U(marks)),y=low(U(uint32_t(marks)>>16));
  bool rlow=pc(p.a[y])>p.n-p.k;
  bool rabove=pc(p.b[y])>=p.k;
  bool babove=pc(p.b[x])>=p.k;
  bool rnotlow=pc(p.b[y])>=p.k-1;
  bool bnotabove=pc(p.a[x])>=p.n-p.k;
  if(rlow||(rabove&&babove)){b--;marks=0;}
  else if(rnotlow&&bnotabove)marks=0;
  else if(p.solved()){
   for(int e=0;e<p.n;e++)if(pc(p.b[e])==p.k-1&&pc(p.a[e])==p.n-p.k){b-=penalty(p,marks,e);marks=0;break;}
  }
 }
 U S=p.full();int kk=p.k;uint32_t kept=0;
 for(int i=0;i<p.n;i++){
  int r=role(marks,i);
  if(r)kept|=uint32_t(1)<<(pc(S&(bit(i)-1))+(r==2?16:0));
  else if(pc(p.a[i])>p.n-p.k){S^=bit(i);kk--;}
  else if(pc(p.b[i])>=p.k)S^=bit(i);
 }
 if(S!=p.full())p=p.induced(S,kk);
 if(!kept&&p.k>p.n+1-p.k)p=p.dual();
 return {p,int(kept),b};
}
H chash(const CState&s){
 H h=s.mark==0?hashp(s.p):hashraw(s.p);
 if(s.mark){auto c=colors(s.p);H markHash=0;
  for(int i=0;i<s.p.n;i++)if(role(s.mark,i))markHash+=mix(c[i]^mix(role(s.mark,i)));
  h=mix(h^mix(markHash)^mix(mcount(s.mark)));
 }
 return mix(h+mix(s.b+40));
}
bool sameC(const CState&a,const CState&b){
 if(a.b!=b.b||a.p.n!=b.p.n||a.p.k!=b.p.k||mcount(a.mark)!=mcount(b.mark))return false;
 if(!a.mark)return equiv(a.p,b.p);
 if(a.mark==b.mark&&a.p.a==b.p.a)return true;
 auto c=colors(a.p),d=colors(b.p);
 array<U,16>cand{};array<int,16>order{},map{};
 for(int i=0;i<a.p.n;i++){
  for(int j=0;j<b.p.n;j++)if(role(a.mark,i)==role(b.mark,j)&&c[i]==d[j]&&pc(a.p.a[i])==pc(b.p.a[j])&&pc(a.p.b[i])==pc(b.p.b[j]))cand[i]|=bit(j);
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
// If a designated b is fixed at the top or r at the bottom,
// the one-unit budget penalty is compulsory, in addition to any
// mandatory skipped comparison to establish the selected rank.
int markerProjection(const CState&s) {
 if(!s.mark)return -1;
 const P&p=s.p;int x=low(U(s.mark)),y=low(U(uint32_t(s.mark)>>16));int best=-1;
 U D=p.b[y]|bit(y),Uu=p.a[x]|p.a[y]|bit(x)|bit(y);
 if(pc(D)<p.k){
  int c=0;for(U z=D;z;z&=z-1)c+=!p.a[low(z)];
  int v=known(p.induced(p.full()^D,p.k-pc(D)));
  if(v>=0)best=max(best,v+c+1);
 }
 if(pc(Uu)<=p.n-p.k){
  int c=0;for(U z=Uu;z;z&=z-1)c+=!p.b[low(z)];
  int v=known(p.induced(p.full()^Uu,p.k));
  if(v>=0)best=max(best,v+c+1);
 }
 return best;
}
uint64_t chooseB[17][17],intervalW[17][17][17];bool intervalReady=false;
// Weighted Pascal tokens: duplicate when r is in L OR b is in U.
// Either property persists when middle members move into L or U.
// b in the singleton answer is a real penalty but not counted here.
uint64_t bracketIntervalValue(const P&p,int marks){
 if(!intervalReady){
  for(int n=0;n<=16;n++){chooseB[n][0]=chooseB[n][n]=1;for(int j=1;j<n;j++)chooseB[n][j]=chooseB[n-1][j-1]+chooseB[n-1][j];}
  for(int k=1;k<=16;k++)for(int i=0;2*i<=k-1;i++)for(int d=1;d<=16;d++)for(int j=0;2*i+2*j+1<=d;j++)intervalW[k][i][d]+=chooseB[i+j][i]*chooseB[d][2*i+2*j+1];
  intervalReady=true;
 }
 U B=U(marks),Rmark=U(uint32_t(marks)>>16);uint64_t val=0;
 for(int i=0;2*i<=p.k-1;i++){
  auto process=[&](U L,bool){
   U rest=p.full()^L,mins=0;for(U z=rest;z;z&=z-1)if(!(p.b[low(z)]&rest))mins|=bit(low(z));
   int d=pc(mins);uint64_t w=intervalW[p.k][i][d];val+=w;
   if(Rmark&L)val+=w;
   else if(!((B|Rmark)&L)){
    int excluded=pc((B|Rmark)&mins);
    val+=intervalW[p.k][i][d-excluded];
   }
  };
  visitIdealMasks(p,p.k-1-2*i,0,0,process);
 }
 return val;
}
int coloredStaticLB(const P&p,int marks,H*compat){
 if(!marks||getenv("MARKED_DISABLE_KRAFT"))return staticlb(p,compat);
 H C=0;int key=0;U B=U(marks),Rmark=U(uint32_t(marks)>>16);
 auto process=[&](U L,bool){
  U R=p.full()^L,mins=0,maxs=0;
  for(U z=L;z;z&=z-1)if(!(p.a[low(z)]&L))maxs|=bit(low(z));
  for(U z=R;z;z&=z-1)if(!(p.b[low(z)]&R))mins|=bit(low(z));
  int b=pc(mins)-1;C+=b+1;for(U z=mins;z;z&=z-1){int i=low(z);int a=pc(maxs&~p.b[i]);U Uu=R^bit(i);bool bad=(Rmark&L)||((B&Uu)&&(Rmark&Uu));key=max(key,a+b+int(bad));}
 };
 visitIdealMasks(p,p.k-1,0,0,process);
 H phi=bracketIntervalValue(p,marks);assert(phi);if(compat)*compat=C;
 return max(key,int(bit_width(phi-1)));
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
 if(p.solved()){if(!mark||b>=1)yes();else no();return n;}
 if(!b){no();return n;}
 int ub=upper(p),lb=known(p);
 if(ub<=b-int(bool(mark))){yes();return n;}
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
 array<U,16>allow=tightMasks(s,b);

 array<int,16>rep{};array<U,16>seen{};
 for(int i=0;i<s.n;i++){rep[i]=i;for(int j=0;j<i;j++)if(role(m,i)==role(m,j)&&s.a[i]==s.a[j]&&s.b[i]==s.b[j]){rep[i]=rep[j];break;}}
 for(int x=0;x<s.n;x++)for(int y=x+1;y<s.n;y++){
  if(!(allow[x]&bit(y)))continue;
  int i=min(rep[x],rep[y]),j=max(rep[x],rep[y]);if(seen[i]&bit(j))continue;seen[i]|=bit(j);
  CNode*a=cget(s.child(x,y),m,b-1);if(!a)return false;if(a->dn==0)continue;
  CNode*d=cget(s.child(y,x),m,b-1);if(!d)return false;if(d->dn==0)continue;
  bool dup=false;for(auto&e:n->edges)if((e.a==a&&e.b==d)||(e.a==d&&e.b==a)){dup=true;break;}
  if(!dup)n->edges.push_back({a,d,x,y});
 }
 n->expanded=true;cexpands++;crecalc(n);return true;
}
void cdfpn(CNode*n,Num phi,Num delta){
 if(cabort||!n->pn||!n->dn)return;cvis++;
 if(chrono::steady_clock::now()>cdeadline){cabort=true;return;}
 if(!n->projected){n->projected=true;if(getenv("MARKED_DISABLE_PROJ")==nullptr&&proj(n->s.p,n->s.b,2)){n->pn=INF;n->dn=0;return;}}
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
// Unreduced exact dynamic program for independent small colored audit.
// No ordinary bounds, symmetry, projections, or marked normalization.
map<array<U,16>,int> rawMemo;
int rawCost(const P&p,int m){
 auto it=rawMemo.find(p.a);if(it!=rawMemo.end())return it->second;
 if(p.solved()){
  int ans=-1;for(int i=0;i<p.n;i++)if(pc(p.b[i])==p.k-1&&pc(p.a[i])==p.n-p.k)ans=i;
  assert(ans>=0);U L=p.b[ans];U B=U(m),R=U(uint32_t(m)>>16);
  return rawMemo[p.a]=penalty(p,m,ans);
 }
 int v=100;
 for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++)if(!((p.a[x]|p.b[x])&bit(y)))v=min(v,1+max(rawCost(p.child(x,y),m),rawCost(p.child(y,x),m)));
 return rawMemo[p.a]=v;
}
int caudit(){
 int cnt=0;
 for(int n=2;n<=6;n++)for(int k=1;k<=n;k++)for(int maskcase=0;maskcase<3;maskcase++){
  P p;p.n=n;p.k=k;
  if(maskcase==1)p=p.child(0,1);
  if(maskcase==2)p=p.child(1,0);
  int m=1|(2<<16);
  rawMemo.clear();int exact=rawCost(p,m);
  for(int b:{exact-1,exact}){
   cpool.clear();ctt.clear();cabort=false;clim=500000;cdeadline=chrono::steady_clock::now()+chrono::seconds(10);
   auto r=cget(p,m,b);cdfpn(r,INF,INF);
   if((b==exact&&r->pn!=0)||(b<exact&&r->dn!=0)){cerr<<"audit mismatch "<<n<<" "<<k<<" "<<maskcase<<" "<<b<<" exact "<<exact<<" pn "<<r->pn<<" dn "<<r->dn<<endl;return 2;}
   cnt++;
  }
  if(maskcase==0)cout<<"joint n "<<n<<" k "<<k<<" cost "<<exact<<endl;
 }
 cout<<"independent raw joint bracket audit "<<cnt<<" passed"<<endl;return 0;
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
 P p;p.n=argc>3?stoi(argv[3]):15;p.k=argc>4?stoi(argv[4]):8;int b=argc>5?stoi(argv[5]):25,m=1|(2<<16);
 if(argc>6){for(int i=0;i<stoi(argv[6]);i++)p=p.child(2*i,2*i+1);b-=stoi(argv[6]);}
 if(argc>7)m=stoi(argv[7]);if(argc>8)markW=stoi(argv[8]);
 cdeadline=chrono::steady_clock::now()+chrono::seconds(sec);
 auto n=cget(p,m,b);assert(n);cdfpn(n,INF,INF);
 cout<<"marked pilot n="<<p.n<<" k="<<p.k<<" mask="<<m<<" weight="<<markW<<" b="<<b<<" result "<<(n->pn==0?"YES":n->dn==0?"NO":"UNKNOWN")<<" pn "<<n->pn<<" dn "<<n->dn<<" nodes "<<cpool.size()<<" exp "<<cexpands<<" visits "<<cvis<<" hits "<<chits<<" yes "<<cyes<<" no "<<cno<<" markerProjected "<<cmarkproj<<" markerDischargedKnown "<<cmarkdeleted<<" markerOrdinaryTight "<<cmarkstop<<endl;
 if(n->pn==0)if(const char* fn=getenv("MARKED_YES"))writeCYes(n,fn);
}
