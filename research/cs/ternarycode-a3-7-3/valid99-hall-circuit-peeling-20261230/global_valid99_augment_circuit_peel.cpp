// Exact minimum-size augmentation via Hall-circuit connected search.
// Each removed blocker must have >=2 incident selected outsiders.
// At each node branch on a singleton-hit blocker with fewest feasible
// additional outsiders, or (if none) the connected frontier.
// Earlier siblings at that pivot are excluded only in their later sibling
// branches, so each complete circuit appears in a unique traversal path.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;using B=bitset<N>;using U=uint64_t;
struct M{U a=0,b=0;};
M operator|(M x,M y){return {x.a|y.a,x.b|y.b};}
M operator&(M x,M y){return {x.a&y.a,x.b&y.b};}
M minusM(M x,M y){return {x.a&~y.a,x.b&~y.b};}
int c(M x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
void setM(M&x,int i){if(i<64)x.a|=1ULL<<i;else x.b|=1ULL<<(i-64);}
template<class F>void each(M x,F f){while(x.a){int i=__builtin_ctzll(x.a);x.a&=x.a-1;f(i);}while(x.b){int i=__builtin_ctzll(x.b);x.b&=x.b-1;f(i+64);}}
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
static B K[N],A[N];static bool bad[N][N];
int main(int argc,char**argv){
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(hd(i,j)<3){bad[i][j]=bad[j][i]=1;K[i].set(j);K[j].set(i);}
 for(int i=0;i<N;i++){A[i]=~K[i];A[i].reset(i);}
 ifstream f(argv[1],ios::binary);uint32_t n,done,base,m;long long edges;f.read((char*)&n,4);f.read((char*)&done,4);f.read((char*)&base,4);f.read((char*)&edges,8);f.read((char*)&m,4);for(uint32_t i=0;i<m;i++){uint32_t k;long long v;f.read((char*)&k,4);f.read((char*)&v,8);}
 int r=atoi(argv[2]),k=r+1,start=atoi(argv[3]),limit=atoi(argv[4]),secs=atoi(argv[5]);assert(r>=2&&r<=10);
 long long nodes=0,dead=0,budget=0,hall=0,pivots=0,peeled=0,corepasses=0,coretests=0;auto t0=chrono::steady_clock::now();bool stop=false;int j;
 auto time=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 for(j=0;j<(int)n;j++){array<int,99>S;for(int&w:S){uint16_t v;f.read((char*)&v,2);w=v;}if(j<start)continue;if(j>=limit)break;if(time()>secs){stop=true;break;}
  assert(is_sorted(S.begin(),S.end())&&S.back()<N&&unique(S.begin(),S.end())==S.end());for(int i=0;i<99;i++)for(int z=0;z<i;z++)assert(!bad[S[i]][S[z]]);
  B in,eligible;array<B,99>by;M bl[N];for(int i=0;i<99;i++){in.set(S[i]);for(size_t x=K[S[i]]._Find_first();x<N;x=K[S[i]]._Find_next(x))setM(bl[x],i);}
  for(int x=0;x<N;x++)if(!in[x]){int z=c(bl[x]);assert(z>0);if(z<=r){eligible.set(x);each(bl[x],[&](int i){by[i].set(x);});}}
  // Pair-support core: every selected word must have for each blocker
  // a compatible selected partner whose joint blocker union fits r.
  // Iterative deletion is necessary and cannot delete any true circuit.
  bool change=true;while(change){change=false;corepasses++;for(size_t x=eligible._Find_first();x<N;x=eligible._Find_next(x)){
    bool ok=true;each(bl[x],[&](int i){if(!ok)return;B p=eligible&A[x]&by[i];bool hit=false;
     for(size_t y=p._Find_first();y<N;y=p._Find_next(y)){coretests++;if(c(bl[x]|bl[y])<=r){hit=true;break;}}if(!hit)ok=false;});
    if(!ok){eligible.reset(x);each(bl[x],[&](int i){by[i].reset(x);});change=true;peeled++;}
  }}
  if(eligible.count()<size_t(k))continue;
  vector<int>V;vector<M>sub(1<<k);
  auto dfs=[&](auto&&self,B allow,M Uall,M once,int t)->bool{
   nodes++;if((nodes&65535)==0&&time()>secs){stop=true;return false;}
   if(t==k){assert(c(Uall)==r&&c(once)==0);vector<int>R;each(Uall,[&](int i){R.push_back(i);});vector<int>T;for(int i=0;i<99;i++)if(find(R.begin(),R.end(),i)==R.end())T.push_back(S[i]);T.insert(T.end(),V.begin(),V.end());assert(T.size()==100&&set<int>(T.begin(),T.end()).size()==100);for(int x:T)for(int y:T)if(x!=y)assert(!bad[x][y]);ofstream o("/tmp/a373-corpus-circuit-ANSWER.txt");for(int x:T){array<int,7>z;for(int v=6;v>=0;v--)z[v]=x%3,x/=3;for(int v:z)o<<v;o<<endl;}cout<<"ACTUAL100 VERIFIED code "<<j<<" radius "<<r<<endl;return true;}
   if(allow.count()<size_t(k-t))return false;
   // Choose pending blocker BEFORE expensive union-budget tests.
   // Its raw partner count is enough to choose a sound pivot.
   B F;
   if(c(once)>0){size_t few=N+1;each(once,[&](int i){B p=allow&by[i];size_t z=p.count();if(z<few){few=z;F=p;}});if(few==0){dead++;return false;}pivots++;}
   else{each(Uall,[&](int i){F|=by[i];});F&=allow;}
   for(size_t x=F._Find_first();x<N;x=F._Find_next(x))if(c(Uall|bl[x])>r){F.reset(x);allow.reset(x);budget++;}
   if(F.none()){dead++;return false;}
   for(size_t x=F._Find_first();x<N;x=F._Find_next(x)){allow.reset(x);M T=Uall|bl[x];int p=1<<t;bool ok=true;
    for(int z=0;z<p;z++){sub[p|z]=sub[z]|bl[x];int a=__builtin_popcount((unsigned)(p|z));if(c(sub[p|z])<(a==k?r:a)){ok=false;break;}}
    if(!ok){hall++;continue;}M no=minusM(once,bl[x])|minusM(bl[x],Uall);
    if(t+1==k&&c(no))continue;
    V.push_back(x);if(self(self,allow&A[x],T,no,t+1))return true;V.pop_back();if(stop)return false;
   }return false;
  };
  vector<int>roots;for(size_t x=eligible._Find_first();x<N;x=eligible._Find_next(x))roots.push_back(x);sort(roots.begin(),roots.end(),[&](int a,int b){return pair(-c(bl[a]),a)<pair(-c(bl[b]),b);});B allow=eligible;for(int x:roots){allow.reset(x);V={int(x)};sub[1]=bl[x];if(dfs(dfs,allow&A[x],bl[x],bl[x],1))return 0;if(stop)break;}
  if(stop)break;
  if(j%1000==999)cout<<"scanned "<<j+1<<" nodes "<<nodes<<" dead "<<dead<<" budget "<<budget<<" Hall "<<hall<<" pivots "<<pivots<<" peeled "<<peeled<<" passes "<<corepasses<<" coretests "<<coretests<<" sec "<<time()<<endl;
 }
 cout<<(stop?"CAP":"END")<<" r "<<r<<" scanned "<<j-start<<" next "<<j<<" nodes "<<nodes<<" dead "<<dead<<" budget "<<budget<<" Hall "<<hall<<" pivots "<<pivots<<" peeled "<<peeled<<" passes "<<corepasses<<" coretests "<<coretests<<" sec "<<time()<<endl;
}
