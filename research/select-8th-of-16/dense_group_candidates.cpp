#include <queue>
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

vector<Row> live[17][17][40];
Row makeRow(const uint16_t*a,int n,int k,int v,int id){
 P p;p.n=n;p.k=k;for(int i=0;i<n;i++)p.a[i]=a[i];p.transpose();Row r{p,v,id,0};
 for(int i=0;i<n;i++){r.e+=pc(p.a[i]);r.in[i]=pc(p.b[i]);r.out[i]=pc(p.a[i]);}
 sort(r.in.begin(),r.in.begin()+n);sort(r.out.begin(),r.out.begin()+n);return r;
}
extern "C" void add_claim(const uint16_t*a,int n,int k,int v,int id){
 if(v<0||v>=40)return;live[n][k][v].push_back(makeRow(a,n,k,v,id));
}
extern "C" int find_claim(const uint16_t*a,int n,int k,int v,int cap){
 if(v<0||v>=40)return -1;Row r=makeRow(a,n,k,v,-1),rev=r;rev.p=r.p.dual();swap(rev.in,rev.out);
 array<int,16> f;int checked=0;
 for(int b=39;b>=v;b--)for(auto&q:live[n][k][b]){
  if(q.e<r.e)continue;
  if(degreeDominates(r,q)){if(++checked>cap)return -1;if(embed(r.p,q.p,f))return q.id;}
  if(n+1==2*k&&degreeDominates(rev,q)){if(++checked>cap)return -1;if(embed(rev.p,q.p,f))return q.id;}
 }
 return -1;
}
extern "C" int get_inclusion(const uint16_t*a,const uint16_t*b,int n,int*out){
 P p,q;p.n=q.n=n;p.k=q.k=1;for(int i=0;i<n;i++){p.a[i]=a[i];q.a[i]=b[i];}p.transpose();q.transpose();
 array<int,16> f;if(!embed(p,q,f))return 0;for(int i=0;i<n;i++)out[i]=f[i];return 1;
}

// Prefer earlier dense hard superposets, not merely the first
// known proof of the query. Returns a checked embedding witness.
extern "C" void sort_claims(){
 for(int n=1;n<=16;n++)for(int k=1;k<=n;k++)for(int b=0;b<40;b++)
  sort(live[n][k][b].begin(),live[n][k][b].end(),[](auto&a,auto&b){return tie(a.e,a.id)>tie(b.e,b.id);});
}
extern "C" int dense_candidates(const uint16_t*a,int n,int k,int v,int maxid,
 int cap,int maxout,int*out){
 if(v<0||v>=40)return 0;
 Row r=makeRow(a,n,k,v,-1),reverse=r;reverse.p=r.p.dual();swap(reverse.in,reverse.out);
 int checked=0,found=0;array<int,16> f;
 // Merge all budget buckets by descending number of known relations.
 using Item=tuple<int,int,int,int>; // density, budget, rank, row index
 priority_queue<Item> heap;
 int rk=n+1-k;
 for(int b=v;b<40;b++)for(int j:{k,rk}){
  auto&bucket=live[n][j][b];if(!bucket.empty())heap.emplace(bucket[0].e,b,j,0);
  if(k==rk)break;
 }
 while(!heap.empty()&&found<maxout&&checked<cap){
  auto [e,b,j,i]=heap.top();heap.pop();auto&bucket=live[n][j][b];auto&q=bucket[i];
  if(i+1<(int)bucket.size())heap.emplace(bucket[i+1].e,b,j,i+1);
  if(e<=r.e)break;if(q.id>=maxid)continue;
  for(int rev=0;rev<2;rev++){
   if((rev?rk:k)!=j)continue;auto&x=rev?reverse:r;
   if(!degreeDominates(x,q))continue;if(++checked>cap)break;
   if(embed(x.p,q.p,f)){
    out[18*found]=q.id;out[18*found+1]=rev;
    for(int z=0;z<n;z++)out[18*found+2+z]=f[z];
    found++;break;
   }
  }
 }
 return found;
}
