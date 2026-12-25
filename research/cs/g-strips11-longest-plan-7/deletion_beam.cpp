// Heuristic beam on monotone deletion DAG. An improvement must disable
// one transition of any current shortest path. Keep target reachable,
// prune exact forward/backward parity capacity, quotient signed-variable
// renamings preserving start and goal. Beam cap is NOT a negative proof.
#define main prefix_iso_main
#include "prefix_beam_iso.cpp"
#undef main
struct Candidate{Node a;int d,ub,dag,raw;uint64_t tie;};
bool eval(Node const&A,int goal,int&d,int&ub,int&dag,int*F=nullptr,int*R=nullptr){
 for(int i=0;i<n;i++)if(!A.a[2*i+1]||(!(goal>>i&1)&&!A.a[2*i]))return false;
 auto M=masks(A);int f[128],r[128];distances(M,0,f);d=f[goal];if(d==255)return false;distances(M,goal,r,true);
 int even=0,odd=0;dag=0;for(int u=0;u<N;u++)if(f[u]!=255&&r[u]!=255){if(__builtin_popcount((unsigned)u)&1)odd++;else even++;dag+=f[u]+r[u]==d;}
 ub=2*min(even,odd)-1;if(ub<L)return false;
 if(F)copy(f,f+N,F);if(R)copy(r,r+N,R);return true;
}
int main(int argc,char**argv){
 n=argc>1?atoi(argv[1]):7;N=1<<n;L=argc>2?atoi(argv[2]):51;W=argc>3?atoi(argv[3]):2000;int goal=argc>4?atoi(argv[4]):7;int seconds=argc>5?atoi(argv[5]):180,mode=argc>6?atoi(argv[6]):0;uint64_t seed=argc>7?stoull(argv[7]):1;mt19937_64 rng(seed);full=N==128?~U(0):bit(N)-1;
 for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];Node A;A.x=goal;for(int e=0;e<2*n;e++)A.a[e]=((1u<<(2*n))-1)^(1<<e);
 if(argc>8){A.a.fill(0);ifstream f(argv[8]);int p,e;while(f>>p>>e)A.a[e]|=1<<p;}
 int dd,uu,gg;if(!eval(A,goal,dd,uu,gg))return 2;
 vector<Candidate>beam{{A,dd,uu,gg,counta(A),rng()}};unordered_set<string>global;global.insert(key(A));int best=dd;long long tried=0,live=0,dup=0;auto t0=chrono::steady_clock::now();
 for(int epoch=0;!beam.empty()&&epoch<2*n*(2*n-1);epoch++){
  vector<Candidate>next;unordered_set<string>rawseen;
  for(auto const&c:beam){
   if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>seconds){cout<<"UNKNOWN capped"<<endl;return 0;}
   int F[128],R[128],d,ub,dag;bool b=eval(c.a,goal,d,ub,dag,F,R);if(!b)continue;auto M=masks(c.a);
   // Choose a shortest path, preferring edges whose supporting guard
   // sets are smaller (fewer forced deletions), random ties.
   vector<pair<int,unsigned>>cuts;int v=goal;
   while(v){vector<tuple<int,int,int,unsigned>>opts;for(int i=0;i<n;i++){int u=v^(1<<i),e=2*i+(v>>i&1);if(F[u]+1==F[v]&&(M[e]&bit(u))){unsigned m=0;for(int p=0;p<2*n;p++)if((c.a.a[e]>>p&1)&&(T[p]&bit(u)))m|=1<<p;opts.emplace_back(__builtin_popcount(m),u,e,m);}}
    assert(!opts.empty());auto q=opts[rng()%opts.size()];if(mode==2)q=*min_element(opts.begin(),opts.end());auto[k,u,e,m]=q;cuts.emplace_back(e,m);v=u;
   }
   sort(cuts.begin(),cuts.end());cuts.erase(unique(cuts.begin(),cuts.end()),cuts.end());
   for(auto[e,m]:cuts){Node B=c.a;B.a[e]&=~m;tried++;string raw((char*)B.a.data(),2*n*2);if(!rawseen.insert(raw).second){dup++;continue;}
    int d,u,g;if(!eval(B,goal,d,u,g))continue;
    if(d>=L){Node conv;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(B.a[e]>>p&1)add(conv,p,e);output(conv,goal,d);return 0;}
    if(d>best){best=d;cout<<"BEST "<<best<<" epoch "<<epoch<<" raw "<<counta(B)<<" dag "<<g<<" ub "<<u<<" tried "<<tried<<endl;}
    auto k=key(B);if(!global.insert(k).second){dup++;continue;}live++;next.push_back({B,d,u,g,counta(B),rng()});
   }
  }
  if(next.empty())break;
  // Allocate beam slices to distance, path scarcity, upper capacity, and
  // high remaining guard capacity rather than one greedy scoring rule.
  vector<Candidate>out;unordered_set<string>picked;
  auto select=[&](auto cmp,int cap){sort(next.begin(),next.end(),cmp);for(auto const&a:next){if((int)out.size()>=cap)break;auto k=key(a.a);if(picked.insert(k).second)out.push_back(a);}};
  if(mode==1){select([](auto const&a,auto const&b){return tuple(a.d,a.ub,-a.dag,a.raw,a.tie)>tuple(b.d,b.ub,-b.dag,b.raw,b.tie);},W/2);}
  else select([](auto const&a,auto const&b){return tuple(a.d,-a.dag,a.ub,a.raw,a.tie)>tuple(b.d,-b.dag,b.ub,b.raw,b.tie);},W/2);
  select([](auto const&a,auto const&b){return tuple(a.d,a.raw,a.ub,-a.dag,a.tie)>tuple(b.d,b.raw,b.ub,-b.dag,b.tie);},3*W/4);
  select([](auto const&a,auto const&b){return tuple(a.d+a.ub/8,a.ub,-a.dag,a.tie)>tuple(b.d+b.ub/8,b.ub,-b.dag,b.tie);},W);
  beam=move(out);cout<<"epoch "<<epoch<<" beam "<<beam.size()<<" next "<<next.size()<<" best "<<best<<" tried "<<tried<<" live "<<live<<" dup "<<dup<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"UNKNOWN heuristic exhausted best "<<best<<" tried "<<tried<<" live "<<live<<endl;
}
