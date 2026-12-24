// Common-prefix adversary: keep the initial ordered 2-key pair
// untouched. Both-extreme restrictions give two distinct ordinary
// ranks on the remaining keys, with one compulsory comparison cost.
// Requires two certified tight lower bounds to forbid any pair query.
// This native pilot only tests a sufficient strategy, not the original lower bound.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
struct QRec{P p;int r,verdict;};
unordered_map<H,vector<QRec>> qmemo;
long long qnodes=0,qlimit=300000,qweak=0,qhard=0,qsuccess=0,qtight=0,qcache=0;
map<int,long long> levels,weakLevels,hardLevels;
bool qabort=false;
int qk1=6,qk2=8;
chrono::steady_clock::time_point qdeadline;
int bound(P p,int rank,int r){
 p.k=rank;
 int v=known(p);
 if(v>=r+1)return v;
 if(v<r&&getenv("DOUBLE_PREFIX_STATIC"))v=max(v,staticlb(p));
 if(getenv("DOUBLE_PREFIX_PROJ")&&v<r&&proj(p,r-1,4))v=r;
 if(getenv("DOUBLE_PREFIX_PROJ")&&v==r&&proj(p,r,4))v=r+1;
 return v;
}
int go(P p,int r){
 if(qabort)return -1;
 if(++qnodes>qlimit||chrono::steady_clock::now()>qdeadline){qabort=true;return -1;}
 levels[r]++;
 H h=mix(hashraw(p)^mix(r+50));
 if(auto it=qmemo.find(h);it!=qmemo.end())for(auto&s:it->second)if(s.r==r&&iso(p,s.p)){qcache++;return s.verdict;}
 int v1=bound(p,qk1,r),v2=bound(p,qk2,r);
 auto ret=[&](int v){qmemo[h].push_back({p,r,v});return v;};
 if(v1>r||v2>r){qhard++;hardLevels[r]++;return ret(1);}
 if(v1<r||v2<r){qweak++;weakLevels[r]++;return ret(0);}
 qtight++;
 if(r==0)return ret(1); // pair-touch forbidden, any other comparison exceeds budget
 array<int,16>rep{};array<U,16>seen{};
 for(int i=0;i<p.n;i++){rep[i]=i;for(int j=0;j<i;j++)if(p.a[i]==p.a[j]&&p.b[i]==p.b[j]){rep[i]=rep[j];break;}}
 for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++)if(!((p.a[x]|p.b[x])&bit(y))){
  int i=min(rep[x],rep[y]),j=max(rep[x],rep[y]);if(seen[i]&bit(j))continue;seen[i]|=bit(j);
  if(go(p.child(x,y),r-1)==1)continue;
  if(go(p.child(y,x),r-1)==1)continue;
  if(qabort)return -1;
  // Failure of both branches to be established by this rule is
  // not a counterexample to the original theorem.
  if(p.n==14&&r>=23)cerr<<"prefix unresolved budget "<<r<<" query "<<x<<" "<<y<<" LB "<<v1<<" "<<v2<<endl;
  return ret(0);
 }
 qsuccess++;return ret(1);
}
int main(int argc,char**argv){
 int n=argc>1?atoi(argv[1]):14;
 qk1=argc>2?atoi(argv[2]):6;qk2=argc>3?atoi(argv[3]):8;
 int r=argc>4?atoi(argv[4]):26;qlimit=argc>5?atoll(argv[5]):300000;
 load("oracle.bin");loadSym();loadUpper();loadBack();loadForward();
 qdeadline=chrono::steady_clock::now()+chrono::seconds(argc>6?atoi(argv[6]):180);
 P p;p.n=n;p.k=qk1;
 int result=go(p,r);
 cout<<"prefix result "<<result<<" nodes "<<qnodes<<" weak "<<qweak<<" immediate hard "<<qhard<<" tight "<<qtight<<" success "<<qsuccess<<" cache "<<qcache<<endl;
 for(auto [b,c]:levels)cout<<"budget "<<b<<" calls "<<c<<" weak "<<weakLevels[b]<<" immediate "<<hardLevels[b]<<endl;
}
