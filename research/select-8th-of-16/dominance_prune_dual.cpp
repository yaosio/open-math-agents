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
 int cap=argc>1?atoi(argv[1]):0;vector<Row>v;int id,n,k,need;
 while(cin>>id>>n>>k>>need){P p;p.n=n;p.k=k;int e=0;for(int i=0;i<n;i++){unsigned a;cin>>a;p.a[i]=U(a);e+=pc(p.a[i]);}p.transpose();Row r{p,need,id,e};for(int i=0;i<n;i++){r.in[i]=pc(p.b[i]);r.out[i]=pc(p.a[i]);}sort(r.in.begin(),r.in.begin()+n);sort(r.out.begin(),r.out.begin()+n);v.push_back(r);}
 sort(v.begin(),v.end(),[](auto&a,auto&b){if(tie(a.p.n,a.p.k)!=tie(b.p.n,b.p.k))return tie(a.p.n,a.p.k)<tie(b.p.n,b.p.k);return tie(a.v,a.e)>tie(b.v,b.e);});
 uint64_t queries=0,words=0;int dropped=0,kept=0,done=0;auto start=chrono::steady_clock::now();
 for(size_t lo=0;lo<v.size();){
  size_t hi=lo+1;while(hi<v.size()&&tie(v[hi].p.n,v[hi].p.k)==tie(v[lo].p.n,v[lo].p.k))hi++;
  int m=hi-lo,n=v[lo].p.n,W=(m+63)/64;vector<uint64_t> mask[32][16],keep(W,0);
  for(int p=0;p<2*n;p++)for(int t=1;t<n;t++)mask[p][t].assign(W,0);
  for(int i=0;i<m;i++){
   auto&r=v[lo+i];for(int p=0;p<2*n;p++){int deg=p<n?r.in[p]:r.out[p-n];for(int t=1;t<=deg;t++)mask[p][t][i/64]|=uint64_t(1)<<(i%64);}
  }
  for(int i=0;i<m;i++){
   auto&r=v[lo+i];bool found=false;array<int,16>f;int checked=0;
   for(int rev=0;rev<=(r.p.k*2==n+1)&&!found;rev++){Row r0=r;if(rev){r0.p=r.p.dual();swap(r0.in,r0.out);}vector<pair<int,int>> cons;
   for(int p=0;p<2*n;p++){int deg=p<n?r0.in[p]:r0.out[p-n];if(deg)cons.push_back({p,deg});}
   // Larger degree constraints are typically most selective, so fail fast.
   sort(cons.begin(),cons.end(),[](auto&a,auto&b){return a.second>b.second;});
   for(int w=i/64;w>=0&&!found;w--){
    uint64_t c=keep[w];if(!c)continue;++words;
    for(auto[p,t]:cons){c&=mask[p][t][w];if(!c)break;}
    while(c){int a=63-__builtin_clzll(c);c^=uint64_t(1)<<a;int j=64*w+a;auto&q=v[lo+j];
     assert(q.v>=r.v);if(q.e<r.e)continue;
     assert(degreeDominates(r0,q));
     if(cap&&checked>=cap)break;
     ++checked;++queries;
     if(embed(r0.p,q.p,f)){found=true;cout<<"DROP "<<r.id<<" VIA "<<q.id<<" "<<rev;for(int x=0;x<n;x++)cout<<" "<<f[x];cout<<"\n";break;}
    }
    if(cap&&checked>=cap)break;
   }
   }
   if(found)dropped++;else{keep[i/64]|=uint64_t(1)<<(i%64);kept++;cout<<"KEEP "<<r.id<<" "<<r.p.n<<" "<<r.p.k<<" "<<r.v;for(int x=0;x<n;x++)cout<<" "<<r.p.a[x];cout<<"\n";}
   if(++done%1000==0)cerr<<"checked "<<done<<" keep "<<kept<<" drop "<<dropped<<" attempts "<<queries<<" words "<<words<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  }
  lo=hi;
 }
 cerr<<"FINAL "<<v.size()<<" keep "<<kept<<" dropped "<<dropped<<" attempts "<<queries<<" words "<<words<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
