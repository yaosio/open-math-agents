// Geometry-free dual verifier. All leaf signs follow from branch inequalities
// and initial basis coordinates by exact nonnegative linear combinations.
// Discovery (optional) uses exact rational phase-I simplex, proof replay doesn't.
#define main native_main_unused
#include "native_check.cpp"
#undef main
#include <unordered_set>
// Rational numbers with checked exact 128-bit intermediates. For dimension <=8,
// input coefficients bounded by 2, basis determinants are small (Hadamard).
// Fail rather than round if any reduced result falls outside int64_t.
struct Rat {
  I a,b;
  Rat(I x=0):a(x),b(1){}
  static Rat make(W x,W y){
    assert(y!=0);if(y<0){x=-x;y=-y;}
    U g=ugcd(x<0?U(-x):U(x),U(y));
    Rat z;z.a=checked(x/W(g));z.b=checked(y/W(g));return z;
  }
  Rat operator+(Rat q)const{return make(W(a)*q.b+W(q.a)*b,W(b)*q.b);}
  Rat operator-(Rat q)const{return make(W(a)*q.b-W(q.a)*b,W(b)*q.b);}
  Rat operator*(Rat q)const{return make(W(a)*q.a,W(b)*q.b);}
  Rat operator/(Rat q)const{return make(W(a)*q.b,W(b)*q.a);}
  Rat& operator+=(Rat q){return *this=*this+q;}
  Rat& operator-=(Rat q){return *this=*this-q;}
  Rat& operator/=(Rat q){return *this=*this/q;}
  bool operator==(Rat q)const{return a==q.a&&b==q.b;}
  bool operator!=(Rat q)const{return !(*this==q);}
  bool operator<(Rat q)const{return W(a)*q.b<W(q.a)*b;}
  bool operator>(Rat q)const{return q<*this;}
  bool operator>=(Rat q)const{return !(*this<q);}
};
static I denominator(Rat x){return x.b;}
static I numerator(Rat x){return x.a;}
struct P {I denominator;vector<pair<I,Vec>> terms;uint64_t hits=0;vector<uint64_t> keys;};
static auto primitive(Vec a,int m) {
  I g=0;for(int i=0;i<m;i++)g=std::gcd(g,a[i]);
  if(g>1)for(int i=0;i<m;i++)a[i]/=g;
  return a;
}
static uint64_t formkey(const Vec&a,int m) {
  uint64_t k=0;for(int i=0;i<m;i++){assert(-127<=a[i]&&a[i]<=127);k=(k<<8)|uint64_t(a[i]+127);}
  return k;
}
static array<unordered_map<uint64_t,vector<P>>,9> proofs;
static uint64_t direct_count=0,pair_count=0,cache_count=0,lp_count=0,pivots=0,loaded=0;
static bool learn=false;
static bool ppcheck(int m,const Vec&target,P&p) {
  assert(p.denominator>0&&!p.terms.empty()&&p.terms.size()<=size_t(m));
  for(auto& [c,f]:p.terms){assert(c>0);for(int i=0;i<m;i++)assert(-127<=f[i]&&f[i]<=127);}
  for(int i=0;i<m;i++){W x=0;for(auto& [c,f]:p.terms)x+=W(c)*f[i];assert(x==W(p.denominator)*target[i]);}
  p.keys.clear();for(auto& [c,f]:p.terms)p.keys.push_back(formkey(f,m));
  return true;
}

// Return a sparse exact certificate; no bounded search or floating tolerance.
static P exact_dual(const Vec&r,const Basis&fs,int m) {
  int k=fs.size(),n=k+m;vector<vector<Rat>> a(m,vector<Rat>(n+1));vector<int> basis(m);
  for(int i=0;i<m;i++){int sg=r[i]<0?-1:1;for(int j=0;j<k;j++)a[i][j]=sg*fs[j][i];
    a[i][k+i]=1;a[i][n]=r[i]*sg;basis[i]=k+i;}
  for(int it=0;;it++){
    assert(it<20000);int e=-1;vector<bool> isbasis(n);for(int i:basis)isbasis[i]=true;
    for(int j=0;j<n;j++)if(!isbasis[j]){
      Rat rc(j<k?0:-1);for(int i=0;i<m;i++)if(basis[i]>=k)rc+=a[i][j];
      if(rc>0){e=j;break;}
    }
    if(e<0)break;
    int v=-1;Rat best;
    for(int i=0;i<m;i++)if(a[i][e]>0){
      Rat q=a[i][n]/a[i][e];assert(q>=0);
      if(v<0||q<best||(q==best&&basis[i]<basis[v])){v=i;best=q;}
    }
    assert(v>=0);Rat s=a[v][e];for(int j=0;j<=n;j++)a[v][j]/=s;
    for(int i=0;i<m;i++)if(i!=v){Rat q=a[i][e];if(q!=0)for(int j=0;j<=n;j++)a[i][j]-=q*a[v][j];}
    basis[v]=e;pivots++;
  }
  I den=1;
  for(int i=0;i<m;i++){
    assert(a[i][n]>=0);
    if(basis[i]>=k){assert(a[i][n]==0);continue;}
    if(a[i][n]==0)continue;
    I d=denominator(a[i][n]);
    // multiplying denominators (not necessarily minimal) then reduce below.
    den=checked(W(den/std::gcd(den,d))*d);
  }
  P p{den,{}};
  for(int i=0;i<m;i++)if(basis[i]<k&&a[i][n]>0){
    Rat x=a[i][n]*den;assert(denominator(x)==1);p.terms.emplace_back(numerator(x),fs[basis[i]]);
  }
  I g=p.denominator;for(auto& [c,f]:p.terms)g=std::gcd(g,c);
  p.denominator/=g;for(auto& [c,f]:p.terms)c/=g;
  ppcheck(m,r,p);return p;
}
static void read_proofs(const char*path) {
  ifstream in(path);assert(in);int m;
  while(in>>m){
    assert(m>=1&&m<=8);Vec r{};for(int i=0;i<m;i++){assert(bool(in>>r[i]));assert(-127<=r[i]&&r[i]<=127);}
    P p;int k;assert(bool(in>>p.denominator>>k));assert(k>=1&&k<=m);
    for(int t=0;t<k;t++){I c;Vec f{};assert(bool(in>>c));for(int i=0;i<m;i++)assert(bool(in>>f[i]));p.terms.emplace_back(c,f);}
    ppcheck(m,r,p);assert(r==primitive(r,m));proofs[m][formkey(r,m)].push_back(move(p));loaded++;
  }
  assert(in.eof());
}
static void write_proofs(const char*path) {
  ofstream out(path);assert(out);
  for(int m=1;m<=8;m++) {
    vector<uint64_t> keys;for(auto& x:proofs[m])keys.push_back(x.first);sort(keys.begin(),keys.end());
    for(auto key:keys){Vec r{};uint64_t q=key;for(int i=m-1;i>=0;i--){r[i]=I(q&255)-127;q>>=8;}
      for(auto& p:proofs[m][key]){
        out<<m;for(int i=0;i<m;i++)out<<' '<<r[i];out<<' '<<p.denominator<<' '<<p.terms.size();
        for(auto& [c,f]:p.terms){out<<' '<<c;for(int i=0;i<m;i++)out<<' '<<f[i];}out<<'\n';
      }
    }
  }
}
struct SignCone {
  Basis forms;int m;unordered_set<uint64_t> fset,done;vector<uint64_t> added;
  struct Frame{bool fresh;uint64_t key;size_t mark;};
  SignCone(Basis fs,int dim):m(dim){
    for(auto f:fs){f=primitive(f,m);if(fset.insert(formkey(f,m)).second)forms.push_back(f);}
  }
  bool proof_available(const P&p)const{
    for(auto k:p.keys)if(!fset.count(k))return false;
    return true;
  }
  void check(Vec r) {
    r=primitive(r,m);uint64_t key=formkey(r,m);
    if(done.count(key)){ct.reused++;return;}
    ct.newrows++;done.insert(key);added.push_back(key);
    if(fset.count(key)){direct_count++;return;}
    auto it=proofs[m].find(key);
    if(it!=proofs[m].end())for(auto& p:it->second)if(proof_available(p)){cache_count++;p.hits++;return;}
    // Exact two-term proof: scale*r=a+g*b, g>0, b primitive and known.
    for(int scale=1;scale<=3;scale++){
      const Vec x=mul(scale,r,m);
      for(auto& a:forms){
        Vec b=primitive(sub(x,a,m),m);
        if(fset.count(formkey(b,m))){pair_count++;return;}
      }
    }
    assert(learn);P p=exact_dual(r,forms,m);
    assert(proof_available(p));p.hits++;proofs[m][key].push_back(move(p));lp_count++;
  }
  Frame push(Vec f){
    f=primitive(f,m);auto k=formkey(f,m);bool fresh=fset.insert(k).second;
    if(fresh)forms.push_back(f);
    return {fresh,k,added.size()};
  }
  void pop(Frame fr){
    while(added.size()>fr.mark){assert(done.erase(added.back())==1);added.pop_back();}
    if(fr.fresh){assert(formkey(forms.back(),m)==fr.key);forms.pop_back();assert(fset.erase(fr.key)==1);}
  }
};
static SignCone init(const Basis&bs,int m){return SignCone(inverse(edge_repr(bs,m),m),m);}
static void check_leaf(Reader&r,int n,SignCone&c0,SignCone&c1,int depth) {
  int a=r.b(),b=r.b(),order=r.b();assert(0<=a&&a<=b&&b<n&&0<=order&&order<3);
  vector<int>A,B,C,seq;for(int i=0;i<=a;i++)A.push_back(i);for(int i=a;i<=b;i++)B.push_back(i);for(int i=b;i<n;i++)C.push_back(i);
  auto add=[&](const vector<int>&x){seq.insert(seq.end(),x.begin(),x.end());};
  if(order==0){add(A);add(C);add(B);}else if(order==1){add(B);add(A);add(C);}else{add(C);add(B);add(A);}
  assert(int(seq.size())==n+2);vector<Pair> es[2];int pp=-1,qq=-1;
  for(int i=0;i<n;i++){int p=r.b(),q=r.b();assert(pp<=p&&qq<=q&&0<=p&&p<=q&&q<n+2);pp=p;qq=q;
    int x=seq[p],y=seq[q];assert(x%2==y%2);es[x%2].push_back({min(x,y)/2,max(x,y)/2});}
  for(int c=0;c<2;c++){assert(int(es[c].size())==(n+1-c)/2);sort(es[c].begin(),es[c].end());
    for(const auto&row:inverse(es[c],(n+1-c)/2))(c?c1:c0).check(row);}
  ct.leaves++;ct.depth=max(ct.depth,uint64_t(depth));
}
static void check_tree(Reader&r,int n,SignCone&c0,SignCone&c1,int depth) {
  int t=r.b();assert(t<=2);if(t==0){check_leaf(r,n,c0,c1,depth);return;}
  int c=t-1,m=(n+1-c)/2;Vec f{};for(int i=0;i<m;i++){f[i]=r.b()-1;assert(-1<=f[i]&&f[i]<=1);}
  SignCone& z=(c==0?c0:c1);
  auto a=z.push(f);check_tree(r,n,c0,c1,depth+1);z.pop(a);
  auto b=z.push(mul(-1,f,m));check_tree(r,n,c0,c1,depth+1);z.pop(b);
}
int main(int argc,char**argv) {
  assert(argc==4||argc==5);string mode=argv[1];assert(mode=="--learn"||mode=="--verify"||mode=="--prune");learn=mode=="--learn";
  if(learn){if(argc==5)read_proofs(argv[4]);}else{assert(argc==(mode=="--prune"?5:4));read_proofs(argv[3]);}
  Reader r(argv[2]);assert(r.b()=='S'&&r.b()=='S'&&r.b()=='C'&&r.b()=='1');
  int n=r.b();assert(2<=n&&n<=16);int m0=(n+1)/2,m1=n/2;auto c0=cones(m0),c1=cones(m1);
  vector<pair<Basis,Basis>> cells;map<pair<Basis,Basis>,int> ids;
  for(const auto&a:c0)for(const auto&b:c1){ids.emplace(make_pair(a,b),int(cells.size()));cells.emplace_back(a,b);}
  vector<bool> pending(cells.size(),true);uint32_t nr=r.u32();
  for(uint32_t j=0;j<nr;j++){
    uint32_t k=r.u32();assert(k<cells.size()&&pending[k]);pending[k]=false;auto[a,b]=cells[k];
    auto aa=mirror(a,m0),bb=mirror(b,m1);if(n%2==0)swap(aa,bb);auto it=ids.find({aa,bb});assert(it!=ids.end());pending[it->second]=false;
    auto x=init(a,m0),y=init(b,m1);check_tree(r,n,x,y,0);
    if(learn&&j%256==255)cerr<<"cell "<<j+1<<"/"<<nr<<", learned "<<lp_count<<", leaves "<<ct.leaves<<"\n";
  }
  assert(r.p==r.d.size()&&none_of(pending.begin(),pending.end(),[](bool a){return a;}));
  if(learn)write_proofs(argv[3]);
  if(mode=="--prune"){
    uint64_t kept=0;
    for(auto& group:proofs)for(auto&[k,v]:group){
      v.erase(remove_if(v.begin(),v.end(),[](const P&p){return p.hits==0;}),v.end());
      stable_sort(v.begin(),v.end(),[](const P&a,const P&b){return a.hits>b.hits;});kept+=v.size();
    }
    cout<<"retained "<<kept<<" used certificates\n";write_proofs(argv[4]);
  }
  cout<<n<<" runs, "<<cells.size()<<" cells, "<<nr<<" reps, "<<ct.leaves<<" leaves, depth "<<ct.depth<<". Verified without extreme-ray geometry.\n";
  cout<<"direct "<<direct_count<<", exact pairs "<<pair_count<<", cached proofs "<<cache_count<<", new exact LP "<<lp_count<<", pivots "<<pivots<<", reused row checks "<<ct.reused<<", loaded "<<loaded<<"\n";
}
