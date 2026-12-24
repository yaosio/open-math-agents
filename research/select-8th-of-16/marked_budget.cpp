// Pilot for designated-low conditional budget; ordinary exact data external.
// Return YES/NO only by decision recurrence or certified ordinary bounds.
// UNKNOWN on limits. No Lean proof claim, no certificate exported yet.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
struct CState {P p; int mark=-1; int b=0;};
CState normalizeMarked(P p,int mark,int b) {
 U S=p.full();int kk=p.k;
 // If mark cannot be strictly below kth, the conditional penalty vanishes.
 if(mark>=0 && pc(p.b[mark])>=p.k-1) mark=-1;
 for(int i=0;i<p.n;i++) {
  if(pc(p.a[i])>p.n-p.k){S^=bit(i);kk--;if(mark==i){b--;mark=-1;}}
  else if(pc(p.b[i])>=p.k){S^=bit(i);if(mark==i)mark=-1;}
 }
 if(mark>=0)mark=pc(S&(bit(mark)-1));
 if(S!=p.full())p=p.induced(S,kk);
 // Duality only after distinction is discharged. Otherwise direction matters.
 if(mark<0 && p.k>p.n+1-p.k)p=p.dual();
 return {p,mark,b};
}
H chash(const CState&s){
 H h=s.mark<0?hashp(s.p):mix(hashraw(s.p)^mix(colors(s.p)[s.mark]));
 return mix(h+mix(s.b+40));
}
bool sameC(const CState&a,const CState&b){
 if(a.b!=b.b||a.p.n!=b.p.n||a.p.k!=b.p.k||(a.mark<0)!=(b.mark<0))return false;
 if(a.mark<0)return equiv(a.p,b.p);
 if(a.mark==b.mark&&a.p.a==b.p.a)return true;
 auto c=colors(a.p),d=colors(b.p);
 array<U,16>cand{};array<int,16>order{},map{};
 for(int i=0;i<a.p.n;i++){
  for(int j=0;j<b.p.n;j++)if((i==a.mark)==(j==b.mark)&&c[i]==d[j]&&pc(a.p.a[i])==pc(b.p.a[j])&&pc(a.p.b[i])==pc(b.p.b[j]))cand[i]|=bit(j);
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
 // Force the marked key and all its known predecessors to be the bottom ideal.
 // Then marked-low penalty is incurred for EVERY remaining input.
 if(s.mark<0)return -1;
 const P&p=s.p;U D=p.b[s.mark]|bit(s.mark);
 if(pc(D)>=p.k)return -1;
 U S=p.full()^D;
 int c=0; for(U z=D;z;z&=z-1)if(!p.a[low(z)])c++;
 int v=known(p.induced(S,p.k-pc(D)));
 return v<0?-1:1+c+v;
}
// Weighted Kraft lower bound. Every leaf in the marked-low class has
// depth <= b-1, so counts twice in a depth-b full binary tree.
// Ordinary Phi* bounds all leaves; restricted FG and dual FG separately
// lower-bound just the marked-low leaves. Also charge the local KEY bound.
int coloredStaticLB(const P&p,int mark,H*compat){
 if(mark<0||getenv("MARKED_DISABLE_KRAFT"))return staticlb(p,compat);
 H C=0,fg=0,fd=0,fgLow=0,fdLow=0,CLow=0;int key=0;unsigned full=p.full();
 auto process=[&](U L,bool valid){
  U R=full^L,mins=0,maxs=0;
  for(U z=L;z;z&=z-1){int i=low(z);if(!valid&&(p.b[i]&R))return;if(!(p.a[i]&L))maxs|=bit(i);}
  for(U z=R;z;z&=z-1){int i=low(z);if(!(p.b[i]&R))mins|=bit(i);}
  int b=pc(mins)-1;assert(b>=0);C+=b+1;fg+=1ULL<<b;
  bool mLow=L&bit(mark);if(mLow){fgLow+=1ULL<<b;CLow+=b+1;}
  for(U z=mins;z;z&=z-1){int i=low(z);U rest=maxs&~p.b[i];int a=pc(rest);key=max(key,a+b+int(mLow));
   if((unsigned(rest)>>i)==0){
    fd+=1ULL<<a;
    U S=L|bit(i);
    if(S&bit(mark)){int r=a+1-int(bool((rest|bit(i))&bit(mark)));if(r>0)fdLow+=1ULL<<(r-1);}
   }
  }
 };
 for(unsigned L=(1u<<(p.k-1))-1;L<=full;L=nextSameCardinality(L,full))process(U(L),false);
 H phi=fg+fd-C+fgLow+fdLow-CLow;assert(phi);if(compat)*compat=C;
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
 if(p.solved()){if(mark<0||b>=1)yes();else no();return n;}
 if(!b){no();return n;}
 int ub=upper(p),lb=known(p);
 if(ub<=b-(mark>=0)){yes();return n;}
 if(lb>b){no();return n;}
 if(mark>=0){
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
 if(s.mark<0||getenv("MARKED_DISABLE_CUTS"))return false;
 const P&p=s.p;int budget=s.b-1,m=s.mark;
 auto D=ideals(p,p.b,min(M,p.k-1)),Uu=ideals(p,p.a,min(M,p.n-p.k));
 for(int sz=1;sz<=M&&sz<p.n;sz++)for(int d=1;d<=sz;d++){
  int u=sz-d,nn=p.n-sz,kk=p.k-d;
  if(d>=int(D.size())||u>=int(Uu.size()))continue;
  if(table[nn][min(kk,nn+1-kk)-1]+sz<budget)continue;
  for(U lo:D[d])if(lo&bit(m))for(U hi:Uu[u]){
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
 for(int i=0;i<s.n;i++){rep[i]=i;for(int j=0;j<i;j++)if(i!=m&&j!=m&&s.a[i]==s.a[j]&&s.b[i]==s.b[j]){rep[i]=rep[j];break;}}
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
 if(p.solved())return rawMemo[p.a]=pc(p.b[m])<p.k-1;
 int v=100;
 for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++)if(!((p.a[x]|p.b[x])&bit(y)))
  v=min(v,1+max(rawCost(p.child(x,y),m),rawCost(p.child(y,x),m)));
 return rawMemo[p.a]=v;
}
int caudit(){
 int cnt=0;
 for(int n=2;n<=5;n++)for(int k=1;k<=n;k++)for(int maskcase=0;maskcase<3;maskcase++){
  P p;p.n=n;p.k=k;
  if(maskcase==1)p=p.child(0,1);
  if(maskcase==2&&n>=3)p=p.child(1,2);
  for(int m=0;m<n;m++){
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
int main(int argc,char**argv){
 load("oracle.bin");loadSym();loadUpper();loadBack();loadForward();usetight=getenv("MARKED_DISABLE_TIGHT")==nullptr;
 if(argc>1&&string(argv[1])=="audit")return caudit();
 clim=argc>1?stoull(argv[1]):300000;int sec=argc>2?stoi(argv[2]):90;
 P p;p.n=argc>3?stoi(argv[3]):15;p.k=argc>4?stoi(argv[4]):8;int b=argc>5?stoi(argv[5]):27,m=0;
 if(argc>6){for(int i=0;i<stoi(argv[6]);i++)p=p.child(2*i,2*i+1);b-=stoi(argv[6]);}
 if(argc>7)m=stoi(argv[7]);
 cdeadline=chrono::steady_clock::now()+chrono::seconds(sec);
 auto n=cget(p,m,b);assert(n);cdfpn(n,INF,INF);
 cout<<"marked pilot n="<<p.n<<" k="<<p.k<<" mark="<<m<<" b="<<b<<" result "<<(n->pn==0?"YES":n->dn==0?"NO":"UNKNOWN")<<" pn "<<n->pn<<" dn "<<n->dn<<" nodes "<<cpool.size()<<" exp "<<cexpands<<" visits "<<cvis<<" hits "<<chits<<" yes "<<cyes<<" no "<<cno<<" markerProjected "<<cmarkproj<<" markerDischargedKnown "<<cmarkdeleted<<" markerOrdinaryTight "<<cmarkstop<<endl;
}
