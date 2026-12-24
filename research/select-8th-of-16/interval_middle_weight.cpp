// Generalized interval potential: assign a nonnegative weight to any
// middle poset. The value below is the maximal local weight satisfying
// a sufficient comparison inequality (conditional proof in notes).
#define INTERVAL_LIB
#include "interval_potential.cpp"
struct WeightRec{P p;uint64_t w;};
unordered_map<H,vector<WeightRec>> memoW;
uint64_t weightNodes=0,weightHits=0,nonanti=0;map<pair<int,int>,uint64_t>positive;
uint64_t middleWeight(P p){
 if(p.n==1)return 1;
 if((p.k-1)%2||(p.n-p.k)%2||p.solved())return 0;
 if(p.k>p.n+1-p.k)p=p.dual();
 H hash=hashp(p);auto it=memoW.find(hash);if(it!=memoW.end())for(auto&r:it->second)if(equiv(p,r.p)){weightHits++;return r.w;}
 weightNodes++;uint64_t best=UINT64_MAX;
 array<int,16>rep{};array<U,16>seen{};
 for(int a=0;a<p.n;a++){rep[a]=a;for(int b=0;b<a;b++)if(p.a[a]==p.a[b]&&p.b[a]==p.b[b]){rep[a]=rep[b];break;}}
 for(int a=0;a<p.n&&best;a++)for(int b=a+1;b<p.n&&best;b++)if(!((p.a[a]|p.b[a])&bit(b))){
  int i=min(rep[a],rep[b]),j=max(rep[a],rep[b]);if(seen[i]&bit(j))continue;seen[i]|=bit(j);
  uint64_t v=middleWeight(p.child(a,b)),w=middleWeight(p.child(b,a));v+=w;
  U S=p.full()^bit(a)^bit(b);
  if(p.k>=3&&!p.b[a]&&!p.b[b])v+=middleWeight(p.induced(S,p.k-2));
  if(p.n-p.k>=2&&!p.a[a]&&!p.a[b])v+=middleWeight(p.induced(S,p.k));
  best=min(best,v);
 }
 assert(best!=UINT64_MAX);
 memoW[hash].push_back({p,best});
 if(best){positive[{p.n,p.k}]++;if(any_of(p.a.begin(),p.a.end(),[](U x){return x!=0;}))nonanti++;}
 return best;
}
int main(int argc,char**argv){
 int maxn=argc>1?atoi(argv[1]):7;setup_interval();auto start=chrono::steady_clock::now();
 for(int n=1;n<=maxn;n+=2)for(int k=1;k<=n;k+=2)if(k<=(n+1)/2){
  P p;p.n=n;p.k=k;uint64_t w=middleWeight(p);
  cout<<"empty "<<n<<" rank "<<k<<" weight "<<w<<" old "<<choose_[(n-1)/2][(k-1)/2]<<" weightNodes "<<weightNodes<<" nonanti-positive "<<nonanti<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 for(auto [p,v]:positive)cout<<"positive "<<p.first<<" "<<p.second<<" "<<v<<"\n";
 cout<<"total weightNodes "<<weightNodes<<" weightHits "<<weightHits<<" nonanti "<<nonanti<<endl;
}
