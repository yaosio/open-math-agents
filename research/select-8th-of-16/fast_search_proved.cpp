// Independent memory-bounded implementation of selection lower-bound
// guard. Prior static lower bounds: Cremer arXiv:2610.18740, Thm5/6.
// Floyd rank-2 formula: Tang & Sun arXiv:2612.27009, Lemma7.
// Published exact oracle is externally sourced, not independently Lean-proved.
// Projection theorem: ProjectionExtension.lean. Horizon search only rejects;
// unknown is not a proof of existence. Collision checks use exact isomorphism.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#include <sys/resource.h>
using namespace std;
using U=uint16_t; using H=uint64_t;
int pc(U x){return popcount(x);}
int low(U x){return countr_zero(x);}
U bit(int i){return U(1u<<i);}
struct P{array<U,16>a{},b{};int n=0,k=0; // rank 1-based
 U full()const{return U((1u<<n)-1);}
 void transpose(){b.fill(0);for(int i=0;i<n;i++)for(U x=a[i];x;x&=x-1)b[low(x)]|=bit(i);}
 P dual()const{P q=*this;swap(q.a,q.b);q.k=n+1-k;return q;}
 P child(int x,int y)const{assert(!((a[x]|b[x])&bit(y)));P q=*this;U lo=b[x]|bit(x),hi=a[y]|bit(y);for(U z=lo;z;z&=z-1)q.a[low(z)]|=hi;q.transpose();return q;}
 P induced(U S,int kk)const{P q;q.n=pc(S);q.k=kk;int i=0;for(U x=S;x;x&=x-1){int j=0;for(U y=S;y;y&=y-1){if(a[low(x)]&bit(low(y)))q.a[i]|=bit(j);j++;}i++;}q.transpose();return q;}
 P reduced()const{U S=full();int kk=k;for(int i=0;i<n;i++)if(pc(a[i])>n-k){S^=bit(i);kk--;}else if(pc(b[i])>=k)S^=bit(i);P q=S==full()?*this:induced(S,kk);if(q.k>q.n+1-q.k)q=q.dual();return q;}
 bool solved()const{for(int i=0;i<n;i++)if(pc(b[i])==k-1&&pc(a[i])==n-k)return true;return false;}
};
H mix(H x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
array<H,16> colors(const P&p){array<H,16> c{},d{};for(int i=0;i<p.n;i++)c[i]=mix(pc(p.a[i])*32+pc(p.b[i])+1);for(int r=0;r<2;r++){for(int i=0;i<p.n;i++){H x=0,y=0;for(U z=p.a[i];z;z&=z-1)x+=mix(c[low(z)]+0x7c);for(U z=p.b[i];z;z&=z-1)y+=mix(c[low(z)]+0x11);d[i]=mix(c[i]^mix(x)^rotl(mix(y),17));}c=d;}return c;}
H hashraw(const P&p){auto c=colors(p);sort(c.begin(),c.begin()+p.n);H h=mix(p.n*32+p.k);for(int i=0;i<p.n;i++)h=mix(h+c[i]);return h;}
H hashp(const P&p){H h=hashraw(p);return p.n+1==2*p.k?min(h,hashraw(p.dual())):h;}
bool isoRec(const P&p,const P&q,const array<U,16>&cand,const array<int,16>&order,array<int,16>&mapping,int d,U used){
 if(d==p.n)return true;
 int i=order[d];
 for(U z=cand[i]&~used;z;z&=z-1){int j=low(z);bool ok=true;for(int u=0;u<d;u++){int x=order[u],y=mapping[x];if(bool(p.a[i]&bit(x))!=bool(q.a[j]&bit(y))||bool(p.a[x]&bit(i))!=bool(q.a[y]&bit(j))){ok=false;break;}}if(ok){mapping[i]=j;if(isoRec(p,q,cand,order,mapping,d+1,used|bit(j)))return true;}}
 return false;
}
bool iso(const P&p,const P&q){if(p.n!=q.n||p.k!=q.k)return false;if(p.a==q.a)return true;auto c=colors(p),d=colors(q);array<U,16>cand{};array<int,16>ord{},map{};for(int i=0;i<p.n;i++){for(int j=0;j<p.n;j++)if(c[i]==d[j]&&pc(p.a[i])==pc(q.a[j])&&pc(p.b[i])==pc(q.b[j]))cand[i]|=bit(j);if(!cand[i])return false;ord[i]=i;}sort(ord.begin(),ord.begin()+p.n,[&](int i,int j){return pc(cand[i])<pc(cand[j]);});return isoRec(p,q,cand,ord,map,0,0);}
bool equiv(const P&p,const P&q){return iso(p,q)||(p.n+1==2*p.k && iso(p.dual(),q));}

struct Rec{H h; array<U,12>a; uint8_t n,k,v;};
vector<Rec> oracle;
void load(const char*fn){ifstream f(fn,ios::binary);assert(f);oracle.reserve(1700000);char s[27];while(f.read(s,27)){P p;p.n=(unsigned char)s[0];p.k=(unsigned char)s[1];assert(p.n<=12&&p.k>=1&&p.k<=p.n);Rec r{};r.n=p.n;r.k=p.k;r.v=(unsigned char)s[2];for(int i=0;i<p.n;i++)r.a[i]=p.a[i]=(unsigned char)s[3+2*i]|((unsigned char)s[4+2*i]<<8);p.transpose();r.h=hashp(p);oracle.push_back(r);}sort(oracle.begin(),oracle.end(),[](const Rec&a,const Rec&b){return a.h<b.h;});cerr<<"oracle "<<oracle.size()<<" records "<<oracle.size()*sizeof(Rec)/(1024*1024)<<" MiB\n";}
int extreme(const P&p){if(p.k>p.n+1-p.k)return extreme(p.dual());if(p.k>2)return -1;int roots=0;unsigned total=0;for(int i=0;i<p.n;i++)if(!p.b[i]){roots++;int d=0;for(int j=0;j<p.n;j++)d+=p.b[j]==bit(i);total+=1u<<d;}if(p.k==1)return roots-1;return roots-2+int(bit_width(total-1));}
int table[17][8]={{},{0},{1},{2,3},{3,4},{4,6,6},{5,7,8},{6,8,10,10},{7,9,11,12},{8,11,12,14,14},{9,12,14,15,16},{10,13,15,17,18,18},{11,14,17,18,19,20},{12,15,18,20,21,22,23},{13,16,19,21,23,24,25},{14,17,20,23,24,26,26,27},{15,18,21,24,26,27,28,28}};
struct SymRec{P p;int t;};
unordered_map<H,vector<SymRec>> sym;
bool usesym=true;int maxKnownN=16;
void loadSym(){ifstream f("sym-oracle.bin",ios::binary);assert(f);char s[34];int count=0;while(f.read(s,34)){P p;p.n=(unsigned char)s[0];p.k=0;int t=(unsigned char)s[1];for(int i=0;i<p.n;i++)p.a[i]=(unsigned char)s[2+2*i]|((unsigned char)s[3+2*i]<<8);p.transpose();sym[hashraw(p)].push_back({p,t});count++;}cerr<<"symmetric states "<<count<<"\n";}
int symLower(P p){int k=p.k;p.k=0;auto it=sym.find(hashraw(p));if(it==sym.end())return -1;for(auto&r:it->second)if(iso(p,r.p))return table[p.n][min(k,p.n+1-k)-1]-r.t;return -1;}

struct ForwardRec{P p;int v;bool checkpoint=false;};unordered_map<H,vector<ForwardRec>> forwardDb;
bool useforward=false;
long long checkpointHits=0;
void loadForwardFile(const char*fn,bool ischeckpoint){ifstream f(fn,ios::binary);assert(f);char s[35];int n=0;while(f.read(s,35)){P p;p.n=(unsigned char)s[0];p.k=(unsigned char)s[1];int v=(unsigned char)s[2];for(int i=0;i<p.n;i++)p.a[i]=(unsigned char)s[3+2*i]|((unsigned char)s[4+2*i]<<8);p.transpose();forwardDb[hashp(p)].push_back({p,v,ischeckpoint});n++;}useforward=true;cerr<<(ischeckpoint?"verified checkpoint lower ":"verified forward lower ")<<n<<"\n";}
void loadForward(){const char*fn=getenv("SELECTION_FORWARD");loadForwardFile(fn?fn:"forward-lower.bin",false);if(const char*ex=getenv("SELECTION_FORWARD_EXTRA"))loadForwardFile(ex,true);}
int forwardBound(const P&p,H ph=0,bool has=false){if(!useforward)return -1;auto it=forwardDb.find(has?ph:hashp(p));int v=-1;if(it!=forwardDb.end())for(auto&r:it->second)if(equiv(p,r.p)){v=max(v,r.v);if(r.checkpoint)checkpointHits++;}return v;}
long long probes=0,kcachehits=0;
int knownExactReduced(const P&p,H ph=0,bool has=false){if(p.solved())return 0;int e=extreme(p);if(e>=0)return e;if(p.n>maxKnownN)return -1;if(p.n>12){int v=forwardBound(p,ph,has);if(usesym)v=max(v,symLower(p));int c=0;for(int i=0;i<p.n;i++){if(pc(p.a[i]|p.b[i])>1)return v;c+=pc(p.a[i]);}return max(v,table[p.n][p.k-1]-c);}probes++;H h=has?ph:hashp(p);auto it=lower_bound(oracle.begin(),oracle.end(),h,[](const Rec&a,H b){return a.h<b;});for(;it!=oracle.end()&&it->h==h;++it){if(it->n!=p.n||it->k!=p.k)continue;P q;q.n=it->n;q.k=it->k;copy(it->a.begin(),it->a.end(),q.a.begin());q.transpose();if(equiv(p,q))return it->v;}return -1;}
int knownReduced(const P&p,H ph=0,bool has=false){
 int w=forwardBound(p,ph,has);
 if(p.n>maxKnownN)return max(w,extreme(p));
 return max(w,knownExactReduced(p,ph,has));
}
// Bounded raw-label oracle cache: hash only indexes; full masks,
// size and rank decide equality. A miss/eviction never affects answers.
struct KC{array<U,16>a{};uint8_t n=0,k=0;int16_t v=-1;};
vector<KC> kc(1u<<18);
int knownFromReduced(const P&p,H ph=0,bool has=false){H h=p.n*32+p.k;for(int i=0;i<p.n;i++)h=(h^p.a[i])*0x9e3779b185ebca87ULL;auto &e=kc[mix(h)&(kc.size()-1)];if(e.n==p.n&&e.k==p.k&&e.a==p.a){kcachehits++;return e.v;}int v=knownReduced(p,ph,has);e={p.a,uint8_t(p.n),uint8_t(p.k),int16_t(v)};return v;}
int known(P p){return knownFromReduced(p.reduced());}
bool scanAllMasks=false,useIdealMasks=false,adaptiveIdealMasks=false;
unsigned nextSameCardinality(unsigned L,unsigned full){
 if(!L)return full+1;unsigned c=L&(-L),r=L+c;
 return r|(((r^L)>>2)>>countr_zero(c));
}
// Disjoint included ideal I and excluded filter E. Each undecided
// element either brings in its whole predecessor set or excludes its
// whole successor set. The two branches partition all valid ideals.
template<class F> void visitIdealMasks(const P&p,int target,U I,U E,F&f){
 assert(!(I&E));U free=p.full()&~(I|E);int need=target-pc(I);
 if(need<0||need>pc(free))return;
 if(!need){f(I,true);return;}
 if(need==pc(free)){f(U(I|free),true);return;}
 int x=-1,score=-1;
 for(U z=free;z;z&=z-1){int i=low(z);int sc=pc((p.a[i]|p.b[i])&free);if(sc>score){x=i;score=sc;}}
 U ni=I|p.b[x]|bit(x),ne=E|p.a[x]|bit(x);
 if(!(ni&E))visitIdealMasks(p,target,ni,E,f);
 if(!(ne&I))visitIdealMasks(p,target,I,ne,f);
}
int staticlb(const P&p,H *compat=nullptr,H *phiv=nullptr){
 H C=0,fg=0,fd=0;int key=0;unsigned full=p.full();
 auto process=[&](U L,bool valid){
  U R=full^L,mins=0,maxs=0;
  for(U z=L;z;z&=z-1){int i=low(z);if(!valid&&(p.b[i]&R))return;if(!(p.a[i]&L))maxs|=bit(i);}
  for(U z=R;z;z&=z-1){int i=low(z);if(!(p.b[i]&R))mins|=bit(i);}
  int b=pc(mins)-1;assert(b>=0);C+=b+1;fg+=1ULL<<b;
  for(U z=mins;z;z&=z-1){int i=low(z);U rest=maxs&~p.b[i];int a=pc(rest);key=max(key,a+b);if((unsigned(rest)>>i)==0)fd+=1ULL<<a;}
 };
 bool useClosure=useIdealMasks;
 if(adaptiveIdealMasks&&!scanAllMasks&&p.n>=13){int e=0;for(int i=0;i<p.n;i++)e+=pc(p.a[i]);useClosure=e>=12;}
 if(useClosure)visitIdealMasks(p,p.k-1,0,0,process);
 else for(unsigned L=scanAllMasks?0:((1u<<(p.k-1))-1);L<=full;L=scanAllMasks?L+1:nextSameCardinality(L,full)){
  if(scanAllMasks&&popcount(L)!=p.k-1)continue;process(U(L),false);
 }
 H phi=fg+fd-C;assert(phi);if(compat)*compat=C;if(phiv)*phiv=phi;return max(key,int(bit_width(phi-1)));
}
vector<vector<U>> ideals(const P&p,const array<U,16>&B,int M){vector<vector<U>>res(M+1);res[0].push_back(0);vector<bool>seen(1u<<p.n);seen[0]=true;for(int s=1;s<=M;s++)for(U D:res[s-1])for(U z=p.full()&~D;z;z&=z-1){int x=low(z);if(B[x]&~D)continue;U DD=D|bit(x);if(!seen[DD]){seen[DD]=true;res[s].push_back(DD);}}return res;}
// Before an expensive oracle query, use the empty-poset upper bound
// on the projected problem. All projected sizes <=15 here have exact
// published values, so if even upper+c <= budget this cut cannot refute.
struct ProjWitness{int D=0,U=0,c=0,v=-1;};
long long cutPruned=0;
bool proj(const P&p,int budget,int M,ProjWitness*w=nullptr){
 int feasible=0;
 for(int s=1;s<=M&&s<p.n;s++)for(int d=0;d<=s;d++){
  int u=s-d,kk=p.k-d,nn=p.n-s;
  if(d>=p.k||u>p.n-p.k)continue;
  if(table[nn][min(kk,nn+1-kk)-1]+s>budget)feasible=max(feasible,s);
 }
 if(!feasible)return false;
 M=feasible;
 auto D=ideals(p,p.b,min(M,p.k-1));auto Uu=ideals(p,p.a,min(M,p.n-p.k));
 for(int s=1;s<=M;s++)for(int d=0;d<=s;d++){
  int u=s-d,nn=p.n-s,kk=p.k-d;
  if(d>=int(D.size())||u>=int(Uu.size()))continue;
  int ub=table[nn][min(kk,nn+1-kk)-1];
  if(ub+s<=budget)continue;
  for(U lo:D[d])for(U hi:Uu[u]){
   if(lo&hi)continue;
   int c=0;
   for(U z=lo;z;z&=z-1)c+=!(p.a[low(z)]&~hi);
   for(U z=hi;z;z&=z-1)c+=!(p.b[low(z)]&~lo);
   if(ub+c<=budget){cutPruned++;continue;}
   U S=p.full()&~(lo|hi);
   int v=known(p.induced(S,kk));if(v>=0&&v+c>budget){if(w)*w={lo,hi,c,v};return true;}
  }
 }
 return false;
}
struct Memo{P p;int b,h;bool result;};unordered_map<H,vector<Memo>> memo;
long long nodes=0,hits=0;bool useproj=true;int maxremove=4;long long nodeLimit=100000;
bool guard(P p,int b,int h){p=p.reduced();if(b<0)return true;if(p.solved())return false;H key=hashp(p);auto it=memo.find(key);if(it!=memo.end())for(auto&m:it->second)if(m.b==b&&m.h==h&&equiv(m.p,p)){hits++;return m.result;}if(nodes++>=nodeLimit)return false;if(nodes%10000==0)cerr<<"progress nodes "<<nodes<<" cache "<<memo.size()<<" probes "<<probes<<"\n";
 int v=known(p);bool result=false;if(v>=0&&v>b)result=true;
 else if(v>=0&&p.n<=12)result=false;
 else if(staticlb(p)>b)result=true;
 else if(useproj&&proj(p,b,maxremove))result=true;
 else if(h>0){result=true;for(int i=0;i<p.n&&result;i++)for(int j=i+1;j<p.n;j++){if((p.a[i]|p.b[i])&bit(j))continue;if(guard(p.child(i,j),b-1,h-1)||guard(p.child(j,i),b-1,h-1))continue;result=false;break;}}
 memo[key].push_back({p,b,h,result});return result;
}
P runner(bool chain){P p;p.n=16;p.k=8;for(int i=0;i<4;i++){int w=4*i;p=p.child(w,w+1).child(w,w+2).child(w+2,w+3);}p=p.child(2,6);p=chain?p.child(6,10):p.child(2,10);return p.child(10,14);}
int main(int argc,char**argv){load("oracle.bin");string mode=argc>1?argv[1]:"runner";int h=argc>2?stoi(argv[2]):1;useproj=argc>3?stoi(argv[3])!=0:true;if(argc>4)maxremove=stoi(argv[4]);if(argc>5)usesym=stoi(argv[5])!=0;if(usesym)loadSym();if(argc>6)nodeLimit=stoll(argv[6]);if(argc>7&&stoi(argv[7]))loadForward();auto start=chrono::steady_clock::now();P p;
 if(mode=="root"){p.n=16;p.k=8;cout<<"root rejected "<<guard(p,28,h)<<endl;}
 else if(mode=="quarter"){p.n=16;p.k=8;for(int w=0;w<16;w+=4)p=p.child(w,w+1).child(w+2,w+3).child(w,w+2);cout<<"quarter rejected "<<guard(p,16,h)<<endl;}
 else if(mode=="chain"||mode=="runner"){p=runner(mode=="chain").reduced();int survivors=0,n=0;for(int i=0;i<p.n;i++)for(int j=i+1;j<p.n;j++){if((p.a[i]|p.b[i])&bit(j))continue;n++;if(guard(p.child(i,j),12,h)||guard(p.child(j,i),12,h))continue;survivors++;}cout<<mode<<" comparisons "<<n<<" survivors "<<survivors<<endl;}
 else if(mode=="verify"){int checked=0;for(size_t i=0;i<oracle.size();i+=997){auto&r=oracle[i];P q;q.n=r.n;q.k=r.k;copy(r.a.begin(),r.a.end(),q.a.begin());q.transpose();int k=known(q);if(k!=r.v||staticlb(q)>k){cerr<<"mismatch "<<i<<" "<<k<<" "<<int(r.v)<<" static="<<staticlb(q)<<" n="<<q.n<<" k="<<q.k<<" masks=";for(int j=0;j<q.n;j++)cerr<<q.a[j]<<",";cerr<<endl;return 3;}checked++;}cout<<"verified "<<checked<<" ranks and static bounds"<<endl;}
 cout<<"nodes "<<nodes<<" hits "<<hits<<" probes "<<probes<<" known-cache-hits "<<kcachehits<<" cuts-pruned "<<cutPruned<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;struct rusage ru{};getrusage(RUSAGE_SELF,&ru);cout<<"peak_rss_KiB "<<ru.ru_maxrss<<endl;return 0;
}
