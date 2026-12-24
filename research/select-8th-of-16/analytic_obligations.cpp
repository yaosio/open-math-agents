// Try to discharge published lower contracts using only analytical
// lower bounds and recursively smaller projections, no comparison
// branching and no imported numerical lower value as a proof.
#define main old_fast_main
#include "fast_search.cpp"
#undef main
struct Fact{P p;int v;};
unordered_map<H,vector<Fact>> yes,no;
long long attempts=0,hit=0,staticproved=0,projectedCount=0;size_t limit=20000;
chrono::steady_clock::time_point deadline;
bool prove(P p,int v){
 if(v<=0)return true;
 p=p.reduced();
 if(++attempts>limit||chrono::steady_clock::now()>deadline)return false;
 if(p.solved())return false;
 int e=extreme(p);if(e>=0)return e>=v;
 H h=hashp(p);
 for(auto& f:yes[h])if(f.v>=v&&equiv(f.p,p)){hit++;return true;}
 for(auto& f:no[h])if(f.v<=v&&equiv(f.p,p))return false;
 if(staticlb(p)>=v){staticproved++;yes[h].push_back({p,v});return true;}
 vector<tuple<int,int,P>> options;
 int M=min(6,p.n-2);
 auto D=ideals(p,p.b,min(M,p.k-1));auto Us=ideals(p,p.a,min(M,p.n-p.k));
 for(int s=1;s<=M;s++)for(int d=0;d<=s;d++){
  int u=s-d,nn=p.n-s,kk=p.k-d;
  if(d>=int(D.size())||u>=int(Us.size())||kk<1||kk>nn)continue;
  if(table[nn][min(kk,nn+1-kk)-1]+s<v)continue;
  for(U lo:D[d])for(U hi:Us[u]){
   if(lo&hi)continue;int c=0;
   for(U z=lo;z;z&=z-1)c+=!(p.a[low(z)]&~hi);
   for(U z=hi;z;z&=z-1)c+=!(p.b[low(z)]&~lo);
   if(table[nn][min(kk,nn+1-kk)-1]+c<v)continue;
   P q=p.induced(p.full()&~(lo|hi),kk).reduced();
   int cost=v-c;int ext=extreme(q);
   if((ext>=0&&ext>=cost)||staticlb(q)>=cost){projectedCount++;yes[h].push_back({p,v});return true;}
   int guess=known(q); if(guess>=0&&guess<cost)continue;
   options.emplace_back(guess<0?4:cost-guess,cost,q);
  }
 }
 sort(options.begin(),options.end(),[](auto&a,auto&b){return tie(get<0>(a),get<2>(a).n,get<1>(a))<tie(get<0>(b),get<2>(b).n,get<1>(b));});
 for(auto&[_,need,q]:options){if(attempts>limit||chrono::steady_clock::now()>deadline)return false;if(prove(q,need)){projectedCount++;yes[h].push_back({p,v});return true;}}
 no[h].push_back({p,v});return false;
}
int main(){
 load("oracle.bin");adaptiveIdealMasks=true;
 int id,n,k,v,done=0,ok=0;auto start=chrono::steady_clock::now();
 while(cin>>id>>n>>k>>v){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned a;cin>>a;p.a[i]=U(a);}p.transpose();attempts=0;deadline=chrono::steady_clock::now()+chrono::milliseconds(300);bool o=prove(p,v);++done;ok+=o;
 if(done%100==0)cout<<"checked "<<done<<" analytical "<<ok<<" static "<<staticproved<<" projectedCount "<<projectedCount<<" reused "<<hit<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
 cout<<"FINAL checked "<<done<<" analytical "<<ok<<" static "<<staticproved<<" projectedCount "<<projectedCount<<" reused "<<hit<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
