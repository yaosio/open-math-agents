// Exact bounded edge repair by enumerating touched vertices, then solving a
// small row-domain CSP. Proof: outside touched set all incident edges fixed.
#include<bits/stdc++.h>
#include <immintrin.h>
using namespace std;using U=uint64_t;using S=uint32_t;
int n,K;array<U,64>A{};vector<pair<int,int>>bad;vector<int>extras;U badMask[64]{}; U uniqueDamage[64][64]{}; U pairNeed[64][64]{}; long long fastReject=0;long long total=0,isolated=0,externalFail=0,domainFail=0,cspNodes=0,edgeBound=0;bool found=false,stopped=false;long long cap;auto st=chrono::steady_clock::now();
int pc(S m){return __builtin_popcount(m);}
vector<int>ids(U m){vector<int>v;for(;m;m&=m-1)v.push_back(__builtin_ctzll(m));return v;}
void save(vector<int>const&V,vector<S>const&row){auto B=A;U T=0;for(int u:V)T|=1ULL<<u;for(int i=0;i<(int)V.size();i++){int u=V[i];B[u]&=~T;for(S q=row[i];q;q&=q-1)B[u]|=1ULL<<V[__builtin_ctz(q)];}
 vector<pair<int,int>>E;for(int i=0;i<n;i++){assert(__builtin_popcountll(B[i])==8);U R=B[i]|1ULL<<i;for(U q=B[i];q;q&=q-1){int j=__builtin_ctzll(q);assert(B[j]>>i&1);R|=B[j];if(i<j)E.emplace_back(i,j);}assert(R==((1ULL<<n)-1));}
 ofstream o("answer-vertex-repair.txt");o<<n<<" "<<E.size()<<"\n";for(auto[u,v]:E)o<<u<<" "<<v<<"\n";cout<<"FOUND touched "<<V.size()<<" total "<<total<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
bool test(U T){
 total++;if(total>cap){stopped=true;return false;}
 // Necessary conditions on each touched row, before any allocation.
 for(U q=T;q;q&=q-1){
   int u=__builtin_ctzll(q);U N=A[u]&T,NEW=T&~A[u]&~(1ULL<<u);
   if(!N||!NEW){fastReject++;return false;}
   if(badMask[u]&~T){
     U reach=0;for(U r=NEW;r;r&=r-1)reach|=A[__builtin_ctzll(r)];
     if((badMask[u]&~T)&~reach){fastReject++;return false;}
   }
   if(!(N&(N-1))){
     int w=__builtin_ctzll(N);bool ok=false;
     for(U r=NEW;r;r&=r-1){int z=__builtin_ctzll(r);if(!(pairNeed[u][w]&~(T|A[z]))){ok=true;break;}}
     if(!ok){fastReject++;return false;}
   }
 }
 auto V=ids(T);int t=V.size();if(t<2)return false;
 vector<S>orig(t);vector<int>d(t);
 for(int i=0;i<t;i++){U N=A[V[i]]&T;if(!N){isolated++;return false;}orig[i]=_pext_u64(N,T);d[i]=pc(orig[i]);}
 vector<vector<S>>D(t);vector<vector<uint8_t>>fixed(t,vector<uint8_t>(t));int lower=0;
 for(int i=0;i<t;i++){
  int u=V[i];U outside=((1ULL<<n)-1)&~T;vector<S>req;
  U reach=A[u]|(1ULL<<u);for(U q=A[u]&outside;q;q&=q-1)reach|=A[__builtin_ctzll(q)];
  for(U q=outside&~reach;q;q&=q-1){int v=__builtin_ctzll(q);S m=_pext_u64(A[v]&T,T);if(!m){externalFail++;return false;}req.push_back(m);}
  sort(req.begin(),req.end(),[](S a,S b){return pc(a)<pc(b);});vector<S>clean;for(S a:req){bool ok=true;for(S b:clean)if((a&b)==b){ok=false;break;}if(ok)clean.push_back(a);}
  int minc=99;
  unordered_set<S>seen;
  auto fill=[&](auto&&self,int p,int k,S R)->void{if(!k){if(R==orig[i])return;if(!seen.insert(R).second)return;D[i].push_back(R);minc=min(minc,pc(R&~orig[i]));return;}for(int j=p;j<t;j++)if(j!=i&&!(R>>j&1)&&t-j>=k)self(self,j+1,k-1,R|(1u<<j));};
  auto gen=[&](auto&&self,S R)->void{int k=d[i]-pc(R);if(k<0)return;S need=0;int b=99;for(S m:clean)if(!(m&R)&&pc(m)<b){need=m;b=pc(m);}
   if(!need){fill(fill,0,k,R);return;}if(!k)return;for(S q=need;q;q&=q-1)self(self,R|(q&-q));};
  gen(gen,0);if(D[i].empty()){domainFail++;return false;}lower+=minc;if(lower>2*K){domainFail++;return false;}
  for(int j=0;j<i;j++)fixed[i][j]=fixed[j][i]=bool(A[u]&A[V[j]]&outside);
 }
 auto compatible=[&](int i,S p,int j,S q){bool edge=p>>j&1;if(edge!=bool(q>>i&1))return false;return edge||fixed[i][j]||(p&q);};
 auto rec=[&](auto&&self,vector<vector<S>>D)->bool{
  cspNodes++;bool changed=true;
  while(changed){changed=false;int need=0;
   for(int i=0;i<t;i++){int mn=99;for(S p:D[i])mn=min(mn,pc(p&~orig[i]));need+=mn;}if(need>2*K)return false;
   for(int i=0;i<t;i++)for(int j=0;j<t;j++)if(i!=j){
    vector<S>R;for(S p:D[i]){bool ok=false;for(S q:D[j])if(compatible(i,p,j,q)){ok=true;break;}if(ok)R.push_back(p);}
    if(R.empty())return false;if(R.size()!=D[i].size()){D[i]=move(R);changed=true;}
   }
  }
  int i=-1,b=INT_MAX;for(int j=0;j<t;j++)if(D[j].size()>1&&int(D[j].size())<b){b=D[j].size();i=j;}
  if(i<0){vector<S>R;for(auto&L:D)R.push_back(L[0]);save(V,R);return true;}
  vector<S>L=D[i];sort(L.begin(),L.end(),[&](S a,S b){return pc(a&~orig[i])<pc(b&~orig[i]);});
  for(S p:L){auto Q=D;Q[i]={p};if(self(self,move(Q)))return true;}return false;
 };
 return rec(rec,move(D));
}
int main(int ac,char**av){K=atoi(av[1]);cap=atoll(av[2]);ifstream f(av[3]);int m;f>>n>>m;for(int i=0,a,b;i<m;i++){f>>a>>b;A[a]|=1ULL<<b;A[b]|=1ULL<<a;}
 U endpoints=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(A[i]>>j&1)&&!(A[i]&A[j])){assert(!(endpoints>>i&1)&&!(endpoints>>j&1));endpoints|=(1ULL<<i)|(1ULL<<j);bad.emplace_back(i,j);badMask[i]|=1ULL<<j;badMask[j]|=1ULL<<i;}
 for(int u=0;u<n;u++)for(U q=A[u];q;q&=q-1){int w=__builtin_ctzll(q);U need=badMask[u];for(U r=A[w]&~(1ULL<<u);r;r&=r-1){int v=__builtin_ctzll(r);if(!(A[u]>>v&1)&&(A[u]&A[v])==(1ULL<<w))need|=1ULL<<v;}pairNeed[u][w]=need;}
 for(int i=0;i<n;i++)if(!(endpoints>>i&1))extras.push_back(i);
 cout<<"K "<<K<<" bad matching "<<bad.size()<<" other vertices "<<extras.size()<<endl;
 // Generate touched sets as unions of at most K old removed edges.
 vector<pair<int,int>>E;for(int u=0;u<n;u++)for(U q=A[u]&((1ULL<<u)-1);q;q&=q-1)E.emplace_back(u,__builtin_ctzll(q));
 int nb=bad.size(),full=(1<<nb)-1;array<int,64>pairId;pairId.fill(-1);
 for(int i=0;i<nb;i++){pairId[bad[i].first]=pairId[bad[i].second]=i;}
 vector<int>adj(nb);for(auto[a,b]:E)if(pairId[a]>=0&&pairId[b]>=0&&pairId[a]!=pairId[b]){adj[pairId[a]]|=1<<pairId[b];adj[pairId[b]]|=1<<pairId[a];}
 vector<int>cover(1<<nb);for(int m=1;m<=full;m++){int i=__builtin_ctz((unsigned)m),r=m&~(1<<i);int v=1+cover[r];for(int q=r&adj[i];q;q&=q-1)v=min(v,1+cover[r&~(q&-q)]);cover[m]=v;}
 unordered_map<U,uint8_t>seen;long long tested=0;long long visits=0;
 auto dfs=[&](auto&&self,U T,int hit,int depth)->bool{
  visits++;if(visits>cap*10){stopped=true;return false;}
  if(cover[full&~hit]>K-depth)return false;
  auto it=seen.find(T);bool first=it==seen.end();if(!first&&it->second<=depth)return false;seen[T]=depth;
  if(hit==full){if(first){tested++;if(test(T))return true;}if(stopped||depth==K)return false;
   for(auto[a,b]:E){U U0=T|(1ULL<<a)|(1ULL<<b);if(U0==T)continue;if(self(self,U0,hit,depth+1))return true;if(stopped)return false;}return false;}
  if(depth==K)return false;
  int i=__builtin_ctz((unsigned)(full&~hit));auto[x,y]=bad[i];
  vector<pair<U,int>>L;for(int u:{x,y})for(U q=A[u];q;q&=q-1){int v=__builtin_ctzll(q);U U0=T|(1ULL<<u)|(1ULL<<v);int h=hit|1<<i;if(pairId[v]>=0)h|=1<<pairId[v];if(cover[full&~h]<=K-depth-1)L.emplace_back(U0,h);}
  sort(L.begin(),L.end());L.erase(unique(L.begin(),L.end()),L.end());
  for(auto[U0,h]:L){if(self(self,U0,h,depth+1))return true;if(stopped)return false;}return false;
 };
 found=dfs(dfs,0,0,0);cout<<"edge-union states "<<seen.size()<<" visits "<<visits<<" touched sets "<<tested<<endl;
 cout<<(found?"FOUND":stopped?"UNKNOWN":"EXACT")<<" sets "<<total<<" fast reject "<<fastReject<<" isolated "<<isolated<<" edge bound "<<edgeBound<<" external fail "<<externalFail<<" domain fail "<<domainFail<<" CSP nodes "<<cspNodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
