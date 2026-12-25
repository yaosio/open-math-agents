// Exact deletion-only search in a fixed optional-rule template.
// A concrete short path support must lose at least one action. Branch by the
// FIRST removed nonmandatory rule, retaining all earlier support rules.
// This partitions the subgraph class without duplicate subsets.
// Goal unreachable in remaining graph => every subgraph unreachable.
// A mandatory-only short path => no subgraph in the branch can qualify.
#define main collect_main
#include "prefix_collect.cpp"
#undef main
using B=uint64_t;vector<pair<int,int>>rules;B all;int goal;
long long nodes=0,unreachable=0,mandatorycut=0,split=0,forced=0;int best=0;
Mask bmasks(B a){Mask m{};while(a){int j=__builtin_ctzll(a);a&=a-1;auto [p,e]=rules[j];m[e]|=T[p]&OLD[e];}return m;}
Node node(B a){Node b;while(a){int j=__builtin_ctzll(a);a&=a-1;auto[p,e]=rules[j];b.a[e]|=1<<p;}return b;}
int distance(B a,int*d){auto m=bmasks(a);distances(m,0,d);return d[goal];}
B path_support(B a,B must,Mask const&m,int const*D){
 // Among shortest walks, prefer minimum number of optional edges.
 int cost[128],par[128];B supp[128]={};fill(cost,cost+N,1000);cost[0]=0;auto mm=bmasks(must);
 for(int h=1;h<=D[goal];h++)for(int v=0;v<N;v++)if(D[v]==h){
  for(int i=0;i<n;i++){int u=v^(1<<i),e=2*i+(v>>i&1);if(D[u]!=h-1||!(m[e]&bit(u)))continue;
   B option=0;B x=a;while(x){int j=__builtin_ctzll(x);x&=x-1;auto[p,ee]=rules[j];if(ee==e&&(T[p]&bit(u)))option|=1ULL<<j;}
   if(!option)abort();if(option&must){option&=must;}else if(option&supp[u])option&=supp[u];
   int j=__builtin_ctzll(option);B ns=supp[u]|(1ULL<<j);int c=cost[u]+(!(mm[e]&bit(u)));
   if(c<cost[v]||(c==cost[v]&&__builtin_popcountll(ns&~must)<__builtin_popcountll(supp[v]&~must))){cost[v]=c;par[v]=u;supp[v]=ns;}
  }
 }
 return supp[goal]&~must;
}
bool dfs(B a,B must){
 nodes++;int D[128];int d=distance(a,D);if(d==255){unreachable++;return false;}if(d>best){best=d;if(best>=L-2)cout<<"BEST "<<best<<" goal "<<goal<<" nodes "<<nodes<<endl;}
 if(d>=L){output(node(a),goal,d);return true;}
 if(must){int M[128];int md=distance(must,M);if(md<L){mandatorycut++;return false;}}
 B hit=path_support(a,must,bmasks(a),D);if(!hit){mandatorycut++;return false;}
 // Evaluate deletion of each path rule once. Unreachable makes that rule
 // mandatory; degree of shortest path increase orders the live branches.
 vector<pair<int,int>>opts;B q=hit;while(q){int j=__builtin_ctzll(q);q&=q-1;int dd[128];int v=distance(a^(1ULL<<j),dd);if(v==255){must|=1ULL<<j;forced++;}else if(v>=L){output(node(a^(1ULL<<j)),goal,v);return true;}else opts.push_back({v,j});}
 if(opts.empty()){mandatorycut++;return false;}
 sort(opts.rbegin(),opts.rend());
 for(auto[v,j]:opts){B z=1ULL<<j;split++;if(dfs(a^z,must))return true;must|=z;}
 return false;
}
int main(int argc,char**argv){
 n=atoi(argv[1]);L=atoi(argv[2]);N=1<<n;full=N==128?~U(0):(bit(N)-1);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];ifstream f(argv[3]);int p,e;while(f>>p>>e)rules.push_back({p,e});sort(rules.begin(),rules.end());rules.erase(unique(rules.begin(),rules.end()),rules.end());if(rules.size()>63)abort();all=(1ULL<<rules.size())-1;
 auto start=chrono::steady_clock::now();vector<int>gs;for(int g=1;g<N;g++)if(__builtin_popcount(g)%2==L%2)gs.push_back(g);if(argc>4){gs.clear();gs.push_back(atoi(argv[4]));}
 int fullD[128];distances(bmasks(all),0,fullD);sort(gs.begin(),gs.end(),[&](int a,int b){return fullD[a]>fullD[b];});
 for(int g:gs){goal=g;long long old=nodes;if(dfs(all,0))return 0;cout<<"goal "<<g<<" nodes "<<nodes-old<<" total "<<nodes<<" best "<<best<<" unreachable "<<unreachable<<" mandatory "<<mandatorycut<<" forced "<<forced<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
 cout<<"EXHAUSTED all template subsets for requested goals; nodes "<<nodes<<" max "<<best<<" (>= target ruled out only for all parity-compatible goals)"<<endl;
}
