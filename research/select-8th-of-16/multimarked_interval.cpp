// Pilot for designated-low conditional budget; ordinary exact data external.
// Return YES/NO only by decision recurrence or certified ordinary bounds.
// UNKNOWN on limits. No Lean proof claim, no certificate exported yet.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
struct CState {P p; int mark=0; int b=0;};
int markW=1;
CState normalizeMarked(P p,int marks,int b) {
 U S=p.full();int kk=p.k; U keptMarks=0;
 for(int i=0;i<p.n;i++){
  bool mark=marks&bit(i);
  if(pc(p.a[i])>p.n-p.k){S^=bit(i);kk--;if(mark)b-=markW;}
  else if(pc(p.b[i])>=p.k){S^=bit(i);}
  else if(mark&&pc(p.b[i])<p.k-1)keptMarks|=bit(pc(S&(bit(i)-1)));
 }
 if(S!=p.full())p=p.induced(S,kk);
 if(!keptMarks&&p.k>p.n+1-p.k)p=p.dual();
 return {p,keptMarks,b};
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
int markerProjection(const CState&s) {
 if(!s.mark)return -1;
 const P&p=s.p;int best=-1;
 for(U z=s.mark;z;z&=z-1){
  int m=low(z);U D=p.b[m]|bit(m);
  if(pc(D)>=p.k)continue;
  U S=p.full()^D;int c=0;
  for(U q=D;q;q&=q-1)if(!p.a[low(q)])c++;
  int v=known(p.induced(S,p.k-pc(D)));
  if(v>=0)best=max(best,v+c+markW*pc(D&s.mark));
 }
 return best;
}
// Phi + (2^w-1) times the marked Phi for each still-relevant key;
// actual leaf penalty is w times the number of markers below the answer.
// Weighted interval token counts. The Pascal injection never removes
// a member of L, so cloning each token 2^(weight*#marked-in-L) times
// is valid as a pathwise Kraft lower bound.
uint64_t intervalW[17][17][17];bool intervalReady=false;
uint64_t markedIntervalValue(const P&p,int marks){
 if(!intervalReady){uint64_t choose[17][17]={};for(int n=0;n<=16;n++){choose[n][0]=choose[n][n]=1;for(int j=1;j<n;j++)choose[n][j]=choose[n-1][j-1]+choose[n-1][j];}
 for(int k=1;k<=16;k++)for(int i=0;2*i<=k-1;i++)for(int d=1;d<=16;d++)for(int j=0;2*i+2*j+1<=d;j++)intervalW[k][i][d]+=choose[i+j][i]*choose[d][2*i+2*j+1];intervalReady=true;}
 uint64_t value=0;
 for(int i=0;2*i<=p.k-1;i++){
  auto process=[&](U L,bool){U R=p.full()^L;int d=0;for(U z=R;z;z&=z-1)if(!(p.b[low(z)]&R))d++;
    int weight=markW*pc(L&marks);assert(weight<32);value+=intervalW[p.k][i][d]<<weight;};
  visitIdealMasks(p,p.k-1-2*i,0,0,process);
 }
 return value;
}
int coloredStaticLB(const P&p,int marks,H*compat){
 if(!marks||getenv("MARKED_DISABLE_KRAFT"))return staticlb(p,compat);
 H C=0,fg=0,fd=0,fgLow=0,fdLow=0,CLow=0;int key=0;unsigned full=p.full();
 auto process=[&](U L,bool valid){
  U R=full^L,mins=0,maxs=0;
  for(U z=L;z;z&=z-1){int i=low(z);if(!valid&&(p.b[i]&R))return;if(!(p.a[i]&L))maxs|=bit(i);}
  for(U z=R;z;z&=z-1){int i=low(z);if(!(p.b[i]&R))mins|=bit(i);}
  int b=pc(mins)-1;assert(b>=0);C+=b+1;fg+=1ULL<<b;
  int mLow=pc(L&marks);fgLow+=H(mLow)<<b;CLow+=mLow*(b+1);
  for(U z=mins;z;z&=z-1){int i=low(z);U rest=maxs&~p.b[i];int a=pc(rest);key=max(key,a+b+markW*mLow);
   if((unsigned(rest)>>i)==0){
    fd+=1ULL<<a;
    U S=L|bit(i),maxA=rest|bit(i);
    int insideMax=pc(S&marks&maxA),insideNonmax=pc(S&marks&~maxA);
    fdLow+=H(insideNonmax)<<a;if(a>0)fdLow+=H(insideMax)<<(a-1);
   }
  }
 };
 for(unsigned L=(1u<<(p.k-1))-1;L<=full;L=nextSameCardinality(L,full))process(U(L),false);
 H phi=fg+fd-C+((1ULL<<markW)-1)*(fgLow+fdLow-CLow);assert(phi);if(compat)*compat=C;
 phi=max(phi,markedIntervalValue(p,marks));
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
 if(p.solved()){if(!mark||b>=markW*pc(mark))yes();else no();return n;}
 if(!b){no();return n;}
 int ub=upper(p),lb=known(p);
 if(ub<=b-markW*pc(mark)){yes();return n;}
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
bool markedCuts(const CState&s,array<U,16>&allowed,int M){
 if(!s.mark||getenv("MARKED_DISABLE_CUTS"))return false;
 const P&p=s.p;int m=s.mark;
 auto D=ideals(p,p.b,min(M,p.k-1)),Uu=ideals(p,p.a,min(M,p.n-p.k));
 for(int sz=1;sz<=M&&sz<p.n;sz++)for(int d=1;d<=sz;d++){
  int u=sz-d,nn=p.n-sz,kk=p.k-d;
  if(d>=int(D.size())||u>=int(Uu.size()))continue;
  if(table[nn][min(kk,nn+1-kk)-1]+sz<s.b-markW*pc(m))continue;
  for(U lo:D[d])if(lo&m)for(U hi:Uu[u]){
   int budget=s.b-markW*pc(lo&m);
   if(lo&hi)continue;
   U X=0,Y=0;
   for(U z=lo;z;z&=z-1)if(!(p.a[low(z)]&~hi))X|=bit(low(z));
   for(U z=hi;z;z&=z-1)if(!(p.b[low(z)]&~lo))Y|=bit(low(z));
   int c=pc(X)+pc(Y);
   if(table[nn][min(kk,nn+1-kk)-1]+c<budget)continue;
   U S=p.full()&~(lo|hi);P Q=p.induced(S,kk);int v=known(Q);
   if(v<0||v+c<budget)continue;
   if(v+c>budget)return true;
   array<int,16>index{};int j0=0;for(U z=S;z;z&=z-1)index[low(z)]=j0++;
   for(int i=0;i<p.n;i++)for(U z=allowed[i];z;z&=z-1){
    int j=low(z);U pair=bit(i)|bit(j);bool no=false;
    if((pair&S)==pair){no=known(Q.child(index[i],index[j]))>v-1||known(Q.child(index[j],index[i]))>v-1;}
    else if((pair&lo)==pair)no=(pair&X)!=pair;
    else if((pair&hi)==pair)no=(pair&Y)!=pair;
    else if((pair&lo)&&(pair&hi))no=true;
    else if(pair&lo)no=!(pair&X);
    else if(pair&hi)no=!(pair&Y);
    if(no)allowed[i]&=~bit(j);
   }
  }
 }
 return false;
}
bool cexpand(CNode*n){
 auto[s,m,b]=n->s;
 array<U,16>allow=tightMasks(s,b);
 if(markedCuts(n->s,allow,2)){n->expanded=true;n->pn=INF;n->dn=0;return true;}
 array<int,16>rep{};array<U,16>seen{};
 for(int i=0;i<s.n;i++){rep[i]=i;for(int j=0;j<i;j++)if(bool(m&bit(i))==bool(m&bit(j))&&s.a[i]==s.a[j]&&s.b[i]==s.b[j]){rep[i]=rep[j];break;}}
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
 if(p.solved()){int penalty=0;for(U z=m;z;z&=z-1)penalty+=markW*int(pc(p.b[low(z)])<p.k-1);return rawMemo[p.a]=penalty;}
 int v=100;
 for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++)if(!((p.a[x]|p.b[x])&bit(y)))
  v=min(v,1+max(rawCost(p.child(x,y),m),rawCost(p.child(y,x),m)));
 return rawMemo[p.a]=v;
}
int caudit(){
 int cnt=0;
 for(int weight=1;weight<=2;weight++)for(int n=2;n<=5;n++)for(int k=1;k<=n;k++)for(int maskcase=0;maskcase<3;maskcase++){
  markW=weight;P p;p.n=n;p.k=k;
  if(maskcase==1)p=p.child(0,1);
  if(maskcase==2&&n>=3)p=p.child(1,2);
  for(int m=1;m<(1<<n);m++)if(pc(m)<=2){
   rawMemo.clear();int exact=rawCost(p,m);
   for(int b:{exact-1,exact}){
    cpool.clear();ctt.clear();cabort=false;clim=500000;cdeadline=chrono::steady_clock::now()+chrono::seconds(10);
    auto r=cget(p,m,b);cdfpn(r,INF,INF);
    if((b==exact&&r->pn!=0)||(b<exact&&r->dn!=0)){cerr<<"audit mismatch "<<n<<" "<<k<<" "<<m<<" "<<maskcase<<" "<<b<<" exact "<<exact<<" pn "<<r->pn<<" dn "<<r->dn<<endl;return 2;}
    cnt++;
   }
  }
 }
 cout<<"independent raw full-poset two-budget audit "<<cnt<<" passed"<<endl;return 0;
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
 cdeadline=chrono::steady_clock::now()+chrono::seconds(sec);
 auto n=cget(p,m,b);assert(n);cdfpn(n,INF,INF);
 cout<<"marked pilot n="<<p.n<<" k="<<p.k<<" mask="<<m<<" weight="<<markW<<" b="<<b<<" result "<<(n->pn==0?"YES":n->dn==0?"NO":"UNKNOWN")<<" pn "<<n->pn<<" dn "<<n->dn<<" nodes "<<cpool.size()<<" exp "<<cexpands<<" visits "<<cvis<<" hits "<<chits<<" yes "<<cyes<<" no "<<cno<<" markerProjected "<<cmarkproj<<" markerDischargedKnown "<<cmarkdeleted<<" markerOrdinaryTight "<<cmarkstop<<endl;
 if(n->pn==0)if(const char* fn=getenv("MARKED_YES"))writeCYes(n,fn);
}
