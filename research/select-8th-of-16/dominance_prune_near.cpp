// Exact relation inclusion up to relabeling. If the MORE constrained
// poset Q is hard at the requested budget, P is hard too.
// We retain a permutation witness; degrees only prune impossibilities.
#define main old_fast_main
#include "fast_search.cpp"
#undef main
struct Row{P p;int v,id,e;array<uint8_t,16> in{},out{};};
bool degreeDominates(const Row&p,const Row&q){for(int i=0;i<p.p.n;i++)if(p.in[i]>q.in[i]||p.out[i]>q.out[i])return false;return true;}
bool embedRec(const P&p,const P&q,const array<U,16>&cand,array<int,16>&f,U used,int depth){
 if(depth==p.n)return true;
 int i=-1,best=17;U opts=0;
 for(int x=0;x<p.n;x++)if(f[x]<0){U c=cand[x]&~used;
  for(U z=c;z;z&=z-1){int y=low(z);bool ok=true;for(int a=0;a<p.n;a++)if(f[a]>=0){if(((p.a[x]&bit(a))&&!(q.a[y]&bit(f[a])))||((p.b[x]&bit(a))&&!(q.b[y]&bit(f[a])))){ok=false;break;}}if(!ok)c&=~bit(y);}
  int size=pc(c);if(!size)return false;if(size<best){best=size;i=x;opts=c;} }
 for(U z=opts;z;z&=z-1){int j=low(z);f[i]=j;if(embedRec(p,q,cand,f,used|bit(j),depth+1))return true;f[i]=-1;}return false;
}
bool embed(const P&p,const P&q,array<int,16>&f){
 if(p.n!=q.n||p.k!=q.k)return false;
 array<U,16> cand{};f.fill(-1);
 for(int i=0;i<p.n;i++){for(int j=0;j<q.n;j++)if(pc(p.a[i])<=pc(q.a[j])&&pc(p.b[i])<=pc(q.b[j]))cand[i]|=bit(j);if(!cand[i])return false;}
 return embedRec(p,q,cand,f,0,0);
}
int main(int argc,char**argv){
 int cap=argc>1?atoi(argv[1]):500;vector<Row>v;int id,n,k,need;
 while(cin>>id>>n>>k>>need){P p;p.n=n;p.k=k;int e=0;for(int i=0;i<n;i++){unsigned a;cin>>a;p.a[i]=U(a);e+=pc(p.a[i]);}p.transpose();Row r{p,need,id,e};for(int i=0;i<n;i++){r.in[i]=pc(p.b[i]);r.out[i]=pc(p.a[i]);}sort(r.in.begin(),r.in.begin()+n);sort(r.out.begin(),r.out.begin()+n);v.push_back(r);}
 sort(v.begin(),v.end(),[](auto&a,auto&b){if(tie(a.p.n,a.p.k)!=tie(b.p.n,b.p.k))return tie(a.p.n,a.p.k)<tie(b.p.n,b.p.k);return tie(a.v,a.e)>tie(b.v,b.e);});
 vector<Row> keep;vector<int> bucket[17][17];int dropped=0,queries=0,done=0;
 auto start=chrono::steady_clock::now();
 for(auto&r:v){bool found=false;array<int,16> f;int checked=0;auto&I=bucket[r.p.n][r.p.k];
  // Later rows have <= requested lower bound. Earlier stronger proven
  // posets can discharge this one if the bound and edge count permit.
  for(auto it=I.rbegin();it!=I.rend();++it){int x=*it;auto&q=keep[x];if(q.e<r.e||q.v<r.v||!degreeDominates(r,q))continue;if(++checked>cap)break;++queries;if(embed(r.p,q.p,f)){found=true;cout<<"DROP "<<r.id<<" VIA "<<q.id;for(int i=0;i<r.p.n;i++)cout<<" "<<f[i];cout<<"\n";break;}}
  if(found)dropped++;else{I.push_back(keep.size());keep.push_back(r);}
  if(++done%1000==0)cerr<<"checked "<<done<<" keep "<<keep.size()<<" drop "<<dropped<<" attempts "<<queries<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 for(auto&r:keep){cout<<"KEEP "<<r.id<<" "<<r.p.n<<" "<<r.p.k<<" "<<r.v;for(int i=0;i<r.p.n;i++)cout<<" "<<r.p.a[i];cout<<"\n";}
 cerr<<"FINAL "<<v.size()<<" keep "<<keep.size()<<" dropped "<<dropped<<" attempts "<<queries<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
