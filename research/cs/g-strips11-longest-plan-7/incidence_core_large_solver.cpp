#define main prefix_main
#include "prefix_collect.cpp"
#undef main
struct Row{int e;vector<pair<unsigned,U>> z;U lo,hi;};
struct Box{uint64_t raw;int g;U starts;Node a;vector<Row> R;};
int g;long long nodes=0,lowcut=0,upcut=0,leaves=0,prunedweight=0,found=0;long long cap=0,deadcut=0,slotcut=0,corridorcut=0,essentialcut=0,macrocut=0;bool stopped=false;int best=0;
U rowmask(int e,unsigned r){U x=0;while(r){int p=__builtin_ctz(r);r&=r-1;x|=T[p];}return x&OLD[e];}
U revreach(Mask const&m,int maxdepth=128){U seen=bit(g),f=seen;for(int d=0;d<maxdepth&&f;d++){f=step(f,m,true)&~seen;seen|=f;}return seen;}

inline U pre(U m,int shift){return shift>=0?m>>shift:m<<(-shift);}
bool redmacro(Node const&a,Mask const&lo,unsigned assigned){
 // Any three-flip commute/restore macro that changes only the target
 // bit is a reachability implication. If it covers all source states
 // uniquely enabled by one action, that action is globally redundant.
 for(int e=0;e<2*n;e++)if(assigned>>e&1){
  unsigned q=a.a[e];if(!q)continue;int de=(e%2?1:-1)*(1<<(e/2));
  while(q){int p=__builtin_ctz(q);q&=q-1;U other=rowmask(e,a.a[e]&~(1u<<p));U need=lo[e]&~other;
   if(!need)return true;
   if(!other)continue; // would require longer sequence; no one-target macro.
   for(int x=0;x<2*n&&need;x++)if(x/2!=e/2){
    int dx=(x%2?1:-1)*(1<<(x/2));
    U alt=lo[x]&pre(other,dx)&pre(lo[x^1],dx+de);
    need&=~alt;
   }
   if(!need)return true;
  }
 }
 return false;
}
bool solve(Box const&b){
 g=b.g;Node a=b.a;Mask low=masks(a),up=low;auto R=b.R;
 // Fixed small bins. Each unknown row's intersection is guaranteed, and
 // its union is an overgraph. Ordering few row choices first saves branches.
 sort(R.begin(),R.end(),[](auto const&a,auto const&b){return a.z.size()<b.z.size();});
 vector<uint64_t>suffix(R.size()+1,1);for(int d=(int)R.size()-1;d>=0;d--){suffix[d]=suffix[d+1]*R[d].z.size();}
 assert(suffix[0]==b.raw);
 for(auto&r:R){low[r.e]=r.lo;up[r.e]=r.hi;}
 // Every candidate is an odd-distance start; >=51 iff not in reverse
 // ball radius 50 and still reverse reachable. Any subtree can only add
 // low edges and remove upper edges.
 auto dfs=[&](auto&&self,int d,U starts)->bool{
  nodes++;if(cap&&nodes>=cap){stopped=true;return false;}
  unsigned fixed=(1u<<14)-1;for(int j=d;j<(int)R.size();j++)fixed&=~(1u<<R[j].e);
  if(d&&redmacro(a,low,fixed)){macrocut++;prunedweight+=suffix[d];return false;}
  U reachable=revreach(up);if(pop(reachable)<L+1||!(starts&reachable)){upcut++;prunedweight+=suffix[d];return false;}
  starts&=reachable;
  // All selected actions are essential to a minimal reachability graph.
  // A guard needs an exclusive source with both endpoints able to reach g
  // even in the upper graph. Unknown rows cannot rescue a missing witness.
  unsigned assigned=0;for(int i=0;i<d;i++)assigned|=1u<<R[i].e;
  for(int e=0;e<2*n;e++)if((assigned>>e&1)||none_of(R.begin()+d,R.end(),[&](auto const&r){return r.e==e;})){
   unsigned q=a.a[e];if(!q)continue;int z=1<<(e/2);
   U can=reachable&(e%2?reachable>>z:reachable<<z)&OLD[e];
   while(q){int p=__builtin_ctz(q);q&=q-1;U unique=can&T[p];unsigned others=a.a[e]&~(1u<<p);while(others){int j=__builtin_ctz(others);others&=others-1;unique&=~T[j];}
    if(!unique){essentialcut++;prunedweight+=suffix[d];return false;}
   }
  }
  U close=bit(g),f=close,corridor=close;U parity=(g==g&&__builtin_popcount(g)%2==0)?EVEN:full^EVEN;
  for(int t=1;t<=L;t++){
   U live=reachable&~close;
   int need=L+1-t,needpar=(need+1)/2,other=need/2;
   U p=t%2?(full^parity):parity;
   if(pop(live&p)<needpar||pop(live&~p)<other){slotcut++;prunedweight+=suffix[d];return false;}
   corridor=step(corridor,up,true)&live;
   if(!corridor){corridorcut++;prunedweight+=suffix[d];return false;}
   if(t==L)break;
   f=step(f,low,true)&~close;close|=f;
  }
  starts&=~close;
  if(!starts){lowcut++;prunedweight+=suffix[d];return false;}
  if(d==(int)R.size()){
   leaves++;int D[128];distances(low,g,D,true);int s=first(starts);assert(D[s]>=L&&D[s]!=255);
   Node out;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(a.a[e]>>p&1)add(out,p^(s>>(p/2)&1),e^(s>>(e/2)&1));output(out,g^s,D[s]);return true;
  }
  auto&r=R[d];for(auto[q,m]:r.z){low[r.e]=up[r.e]=m;a.a[r.e]=q;if(self(self,d+1,starts))return true;if(stopped)return false;}
  low[r.e]=r.lo;up[r.e]=r.hi;return false;
 };
 return dfs(dfs,0,b.starts);
}
int main(int argc,char**argv){ifstream f(argv[1]);int B;f>>n>>L>>B;N=1<<n;full=N==128?~U(0):bit(N)-1;for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int u=0;u<N;u++)if(__builtin_popcount((unsigned)u)%2==0)EVEN|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 vector<Box>A(B);
 for(auto&b:A){uint64_t l,h;int k;f>>b.raw>>b.g>>l>>h>>k;b.starts=U(l)|(U(h)<<64);for(int i=0;i<14;i++)f>>b.a.a[i];while(k--){Row r;int z;f>>r.e>>z;r.lo=full;r.hi=0;while(z--){unsigned q;f>>q;U m=rowmask(r.e,q);r.z.emplace_back(q,m);r.lo&=m;r.hi|=m;}assert(!r.z.empty());b.R.push_back(move(r));}}
 assert(f);int begin=atoi(argv[2]),end=min(B,atoi(argv[3]));if(argc>4)cap=atoll(argv[4]);auto t=chrono::steady_clock::now();
 for(int i=begin;i<end;i++){auto&b=A[i];long long o=nodes,w=prunedweight;if(solve(b))return 0;if(stopped){cout<<"UNKNOWN index "<<i<<" nodes "<<nodes<<" partial weight "<<prunedweight-w<<endl;return 0;}assert(prunedweight-w==(long long)b.raw);cout<<"PART "<<i<<" raw "<<b.raw<<" nodes "<<nodes-o<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
 cout<<"DONE "<<begin<<" "<<end<<" nodes "<<nodes<<" macro "<<macrocut<<" essential "<<essentialcut<<" slots "<<slotcut<<" corridor "<<corridorcut<<" lowcut "<<lowcut<<" upcut "<<upcut<<" raw "<<prunedweight<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
