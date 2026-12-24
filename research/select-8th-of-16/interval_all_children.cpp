// All child potentials in one ideal pass. The formula is independently
// checked against direct successor enumeration before using it.
#define INTERVAL_LIB
#include "interval_potential.cpp"
using Mat = array<array<uint64_t,16>,16>;
struct ChildValues{Mat full{},axis{};uint64_t total=0,old=0;};
ChildValues allChild(const P&p){
 ChildValues v;
 const U full=p.full();
 for(int i=0;2*i<=p.k-1;i++){
  auto process=[&](U L,bool){
   U rem=full^L,mins=0;for(U z=rem;z;z&=z-1)if(!(p.b[low(z)]&rem))mins|=bit(low(z));
   int d=pc(mins);uint64_t a=weights[p.k][i][d],b=weights[p.k][i][d-1];
   uint64_t old=(i==0?1ull<<(d-1):choose_[d][2*i+1]);
   uint64_t oldb=(i==0?(d>1?1ull<<(d-2):0):choose_[d-1][2*i+1]);
   v.total+=a;v.old+=old;
   // Record a loss from the original potential for each hypothetical x<y.
   for(U z=rem;z;z&=z-1){int x=low(z);
    for(U w=L;w;w&=w-1){int y=low(w);v.full[x][y]+=a;v.axis[x][y]+=old;}
    for(U w=mins;w;w&=w-1){int y=low(w);v.full[x][y]+=a-b;v.axis[x][y]+=old-oldb;}
   }
  };
  visitIdealMasks(p,p.k-1-2*i,0,0,process);
 }
 for(int x=0;x<p.n;x++)for(int y=0;y<p.n;y++){
  assert(v.full[x][y]<=v.total&&v.axis[x][y]<=v.old);
  v.full[x][y]=v.total-v.full[x][y];v.axis[x][y]=v.old-v.axis[x][y];
 }
 return v;
}
int main(int argc,char**argv){
 setup_interval();bool audit=argc>1&&string(argv[1])=="audit";
 int sid,id,n,k,b,g,x;long long parents=0,groups=0,hit=0,hg=0,queries=0,newQ=0,oldQ=0,extra=0,audited=0;auto start=chrono::steady_clock::now();
 while(cin>>sid>>id>>n>>k>>b>>g){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){cin>>x;p.a[i]=x;}p.transpose();parents++;groups+=g;
  auto C=allChild(p);uint64_t budget=1ull<<(b-1);long long q=0,h=0,o=0;array<U,16>newmask{},oldmask{};
  for(int a=0;a<n;a++)for(int c=a+1;c<n;c++)if(!((p.a[a]|p.b[a])&bit(c))){
   q++;
   if(audit){
    uint64_t o1,o2;auto p1=interval(p.child(a,c),&o1),p2=interval(p.child(c,a),&o2);
    assert(p1==C.full[a][c]&&p2==C.full[c][a]&&o1==C.axis[a][c]&&o2==C.axis[c][a]);audited++;
   }
   bool old=max(C.axis[a][c],C.axis[c][a])>budget;
   bool now=max(C.full[a][c],C.full[c][a])>budget;
   if(now&&!old)old=max(staticlb(p.child(a,c)),staticlb(p.child(c,a)))>b-1;
   if(now){newmask[a]|=bit(c);newmask[c]|=bit(a);}
   if(old){oldmask[a]|=bit(c);oldmask[c]|=bit(a);}
   h+=now;o+=old;
  }
  queries+=q;newQ+=h;oldQ+=o;if(h==q){hit++;hg+=g;}
  if(h>o){extra++;cout<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<" "<<q<<" "<<o<<" "<<h;for(int a=0;a<n;a++)cout<<" "<<newmask[a];for(int a=0;a<n;a++)cout<<" "<<oldmask[a];cout<<"\n";}
 }
 cerr<<"parents "<<parents<<" groups "<<groups<<" fullPhi "<<hit<<" fullGroups "<<hg<<" queries "<<queries<<" oldamongnew "<<oldQ<<" new "<<newQ<<" parentsExtra "<<extra<<" audited "<<audited<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
