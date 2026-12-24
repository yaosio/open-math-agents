// Exact minimax for a selection game with one consecutive two-key block.
// No ordinary lower/upper indexes, projections, or heuristic pruning.
// Isomorphisms preserve the double block. Intended for small instances.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
struct Key {P p;int marker;};
struct Row {Key s;int cost;};
unordered_map<H,vector<Row>> amemo;
long long avisits=0;
int weight(U s,int m){return pc(s)+int(bool(s&bit(m)));}
bool terminal(const P&p,int m) {
 for(int x=0;x<p.n;x++)if(pc(p.a[x]|p.b[x])==p.n-1){
  int lo=weight(p.b[x],m);
  if(lo<p.k&&p.k<=lo+1+int(x==m))return true;
 }
 return false;
}
bool same(const Key&a,const Key&b){
 if(a.p.n!=b.p.n||a.p.k!=b.p.k)return false;
 auto c=colors(a.p),d=colors(b.p);
 array<U,16>cand{};array<int,16>order{},map{};
 for(int i=0;i<a.p.n;i++){
  for(int j=0;j<b.p.n;j++)if((i==a.marker)==(j==b.marker)&&c[i]==d[j]&&pc(a.p.a[i])==pc(b.p.a[j])&&pc(a.p.b[i])==pc(b.p.b[j]))cand[i]|=bit(j);
  if(!cand[i])return false;order[i]=i;
 }
 sort(order.begin(),order.begin()+a.p.n,[&](int i,int j){return pc(cand[i])<pc(cand[j]);});
 return isoRec(a.p,b.p,cand,order,map,0,0);
}
int exact(const P&p,int marker){
 if(terminal(p,marker))return 0;
 auto c=colors(p);H h=mix(hashraw(p)^mix(c[marker]));
 if(auto it=amemo.find(h);it!=amemo.end())for(auto&r:it->second)if(same({p,marker},r.s))return r.cost;
 avisits++;int ans=100;
 array<int,16>rep{};array<U,16>seen{};
 for(int i=0;i<p.n;i++){rep[i]=i;for(int j=0;j<i;j++)if((i==marker)==(j==marker)&&p.a[i]==p.a[j]&&p.b[i]==p.b[j]){rep[i]=rep[j];break;}}
 for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++)if(!((p.a[x]|p.b[x])&bit(y))){
  int i=min(rep[x],rep[y]),j=max(rep[x],rep[y]);if(seen[i]&bit(j))continue;seen[i]|=bit(j);
  int a=exact(p.child(x,y),marker);
  if(a+1>=ans)continue;
  int b=exact(p.child(y,x),marker);
  ans=min(ans,1+max(a,b));
 }
 assert(ans<100);amemo[h].push_back({{p,marker},ans});return ans;
}
int main(int argc,char**argv){
 int maxn=argc>1?atoi(argv[1]):7;
 for(int n=2;n<=maxn;n++){
  for(int k=1;k<=(n+2)/2;k++){
   amemo.clear();avisits=0;P p;p.n=n;p.k=k;
   auto st=chrono::steady_clock::now();int a=exact(p,0);
   cout<<"original "<<n+1<<" rank "<<k<<" weighted "<<a<<" states "<<avisits<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
  }
 }
}
