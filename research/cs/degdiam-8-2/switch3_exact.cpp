#define main switch_original_main
#include "switch_search.cpp"
#undef main
struct M3{int a,b,c,d,e,f;};
void run(Graph&g,M3 x){g.drop(x.a,x.b);g.drop(x.c,x.d);g.drop(x.e,x.f);g.make(x.a,x.c);g.make(x.b,x.e);g.make(x.d,x.f);}
void back(Graph&g,M3 x){g.drop(x.a,x.c);g.drop(x.b,x.e);g.drop(x.d,x.f);g.make(x.a,x.b);g.make(x.c,x.d);g.make(x.e,x.f);}
int main(int ac,char**av){ifstream f(av[1]);int n,m;f>>n>>m;vector<pair<int,int>>E(m);for(auto&[a,b]:E)f>>a>>b;Graph g;g.init(n,E);g.verify();long long tested=0;int best=g.bad;auto st=chrono::steady_clock::now();
 // Every 3-edge alternating-cycle switch repairing a bad pair must add a
 // direct edge or an edge from one endpoint to an old neighbor of the other.
 set<pair<int,int>>desired;for(int u=0;u<n;u++)for(U q=g.miss[u]&((1ULL<<u)-1);q;q&=q-1){int v=__builtin_ctzll(q);desired.emplace(min(u,v),max(u,v));for(U a=g.A[u];a;a&=a-1){int x=__builtin_ctzll(a);desired.emplace(min(v,x),max(v,x));}for(U b=g.A[v];b;b&=b-1){int x=__builtin_ctzll(b);desired.emplace(min(u,x),max(u,x));}}
 for(auto[a,c]:desired)if(a!=c&&!(g.A[a]>>c&1))for(U x=g.A[a];x;x&=x-1)for(U y=g.A[c];y;y&=y-1){
  int b=__builtin_ctzll(x),d=__builtin_ctzll(y);if(a==d||b==c||b==d)continue;U forbidden=(1ULL<<a)|(1ULL<<b)|(1ULL<<c)|(1ULL<<d);
  for(auto[e,f]:E)if(!(forbidden>>e&1)&&!(forbidden>>f&1)){
   for(int t=0;t<2;t++){
    if(!(g.A[b]>>e&1)&&!(g.A[d]>>f&1)){M3 x{a,b,c,d,e,f};run(g,x);tested++;
     if(g.bad<best){best=g.bad;cout<<"best "<<best<<" eval "<<tested<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;g.save("best3-"+string(av[2])+".txt");}
     if(!g.bad){g.save("answer3-"+string(av[2])+".txt");return 0;}back(g,x);
    }swap(e,f);
   }
  }
 }
 g.verify();cout<<"EXACT desired edges "<<desired.size()<<" evaluated "<<tested<<" best "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
