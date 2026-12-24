// Original leaf correctness, but adversary promises the first
// ordered pair stays adjacent. Keep both endpoint labels distinct.
// A state has such a linear extension iff (0,1) is a cover.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
struct ARow {P p;int cost;};
unordered_map<H,vector<ARow>> amemo;
long long avisits=0;
bool possible(const P&p){return !(p.a[0]&p.b[1]);}
int color(int i){return i<2?i+1:0;}
bool same(const P&a,const P&b){
 if(a.n!=b.n||a.k!=b.k)return false;
 auto c=colors(a),d=colors(b);
 array<U,16>cand{};array<int,16>order{},map{};
 for(int i=0;i<a.n;i++){
  for(int j=0;j<b.n;j++)if(color(i)==color(j)&&c[i]==d[j]&&pc(a.a[i])==pc(b.a[j])&&pc(a.b[i])==pc(b.b[j]))cand[i]|=bit(j);
  if(!cand[i])return false;order[i]=i;
 }
 sort(order.begin(),order.begin()+a.n,[&](int i,int j){return pc(cand[i])<pc(cand[j]);});
 return isoRec(a,b,cand,order,map,0,0);
}
int exact(const P&p){
 if(p.solved())return 0;
 assert(possible(p));
 auto c=colors(p);H h=mix(hashraw(p)^mix(c[0])^mix(c[1]+1));
 if(auto it=amemo.find(h);it!=amemo.end())for(auto&r:it->second)if(same(p,r.p))return r.cost;
 avisits++;int ans=100;
 array<int,16>rep{};array<U,16>seen{};
 for(int i=0;i<p.n;i++){rep[i]=i;for(int j=0;j<i;j++)if(color(i)==color(j)&&p.a[i]==p.a[j]&&p.b[i]==p.b[j]){rep[i]=rep[j];break;}}
 for(int x=0;x<p.n;x++)for(int y=x+1;y<p.n;y++)if(!((p.a[x]|p.b[x])&bit(y))){
  int i=min(rep[x],rep[y]),j=max(rep[x],rep[y]);if(seen[i]&bit(j))continue;seen[i]|=bit(j);
  P a=p.child(x,y),b=p.child(y,x);
  int v=possible(a)?exact(a):-1;
  if(v+1>=ans)continue;
  int w=possible(b)?exact(b):-1;
  assert(v>=0||w>=0);
  ans=min(ans,1+max(v,w));
 }
 assert(ans<100);amemo[h].push_back({p,ans});return ans;
}
int main(int argc,char**argv){
 int maxn=argc>1?atoi(argv[1]):8;
 for(int n=3;n<=maxn;n++){
  for(int k=1;k<=(n+1)/2;k++){
   amemo.clear();avisits=0;P p;p.n=n;p.k=k;p=p.child(0,1);
   auto st=chrono::steady_clock::now();int a=exact(p);
   cout<<"original "<<n<<" rank "<<k<<" adjacency-certified "<<a<<" states "<<avisits<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
  }
 }
}
