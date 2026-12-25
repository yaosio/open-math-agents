// Exact bounded deleted-edge search with mandatory touched-vertex damage witnesses.
#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;using U=uint64_t;using S=uint32_t;
struct Mask{array<U,4>a{};bool operator==(Mask const&o)const{return a==o.a;}};
struct H{size_t operator()(Mask const&m)const{size_t h=0;for(U x:m.a)h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;}};
void put(Mask&m,int i){m.a[i/64]|=1ULL<<(i%64);}bool has(Mask const&m,int i){return m.a[i/64]>>(i%64)&1;}
int n,K;array<U,64>A{};vector<pair<int,int>>E,bad;vector<vector<U>>damage;vector<U>touchEdge;long long nodes=0,tests=0,csp=0,pruned=0,cap;bool stop=false;auto st=chrono::steady_clock::now();unordered_set<Mask,H>seen;
vector<int>ids(U m){vector<int>v;for(;m;m&=m-1)v.push_back(__builtin_ctzll(m));return v;}
int pc(S m){return __builtin_popcount(m);}
void save(array<U,64> const&B){vector<pair<int,int>>L;for(int i=0;i<n;i++){assert(__builtin_popcountll(B[i])==8);U R=B[i]|(1ULL<<i);for(U q=B[i];q;q&=q-1){int j=__builtin_ctzll(q);assert(B[j]>>i&1);R|=B[j];if(i<j)L.emplace_back(i,j);}assert(R==((1ULL<<n)-1));}ofstream o("answer-damage-repair.txt");o<<n<<" "<<L.size()<<"\n";for(auto[u,v]:L)o<<u<<" "<<v<<"\n";cout<<"FOUND nodes "<<nodes<<" tests "<<tests<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
// With an exact removed edge set, all retained edges remain fixed. Add only
// originally absent edges within T, meeting each resulting deficit.
bool repair(U T,vector<int>const& R){
 tests++;auto B=A;for(int e:R){auto[u,v]=E[e];B[u]&=~(1ULL<<v);B[v]&=~(1ULL<<u);}auto V=ids(T);int t=V.size();vector<S>keep(t),allowed(t);vector<int>d(t);
 vector<vector<S>>D(t);vector<vector<uint8_t>>outsideCommon(t,vector<uint8_t>(t));
 U outside=((1ULL<<n)-1)&~T;
 for(int i=0;i<t;i++){
  int u=V[i];keep[i]=_pext_u64(B[u]&T,T);allowed[i]=((1u<<t)-1)&~_pext_u64(A[u]&T,T)&~(1u<<i);d[i]=8-__builtin_popcountll(B[u]);assert(d[i]>0);if(pc(allowed[i])<d[i])return false;
  // Pairs to untouched v not covered in retained graph need one new
  // neighbor from N(v), and those neighbors must be in T.
  U reach=B[u]|(1ULL<<u);for(U q=B[u];q;q&=q-1)reach|=B[__builtin_ctzll(q)];
  vector<S>req;for(U q=outside&~reach;q;q&=q-1){int v=__builtin_ctzll(q);S r=_pext_u64(B[v]&T,T)&allowed[i];if(!r)return false;req.push_back(r);}
  sort(req.begin(),req.end(),[](S a,S b){return pc(a)<pc(b);});vector<S>clean;for(S r:req){bool ok=true;for(S q:clean)if((r&q)==q){ok=false;break;}if(ok)clean.push_back(r);}
  unordered_set<S>seenD;
  auto fill=[&](auto&&self,S avail,int k,S row)->void{if(!k){if(seenD.insert(row).second)D[i].push_back(row|keep[i]);return;}while(pc(avail)>=k){S b=avail&-avail;avail^=b;self(self,avail,k-1,row|b);}};
  auto hit=[&](auto&&self,S row)->void{int k=d[i]-pc(row);if(k<0)return;S r=0;int b=99;for(S q:clean)if(!(q&row)&&pc(q)<b){r=q;b=pc(q);}if(!r){fill(fill,allowed[i]&~row,k,row);return;}if(!k)return;for(S q=r;q;q&=q-1)self(self,row|(q&-q));};hit(hit,0);if(D[i].empty())return false;
  for(int j=0;j<i;j++)outsideCommon[i][j]=outsideCommon[j][i]=bool(B[u]&B[V[j]]&outside);
 }
 auto compatible=[&](int i,S p,int j,S q){bool edge=p>>j&1;if(edge!=bool(q>>i&1))return false;return edge||outsideCommon[i][j]||(p&q);};
 auto rec=[&](auto&&self,vector<vector<S>>D)->bool{
  csp++;bool change=true;while(change){change=false;for(int i=0;i<t;i++)for(int j=0;j<t;j++)if(i!=j){vector<S>L;for(S p:D[i]){bool ok=false;for(S q:D[j])if(compatible(i,p,j,q)){ok=true;break;}if(ok)L.push_back(p);}if(L.empty())return false;if(L.size()!=D[i].size()){D[i]=move(L);change=true;}}}
  int i=-1,b=INT_MAX;for(int j=0;j<t;j++)if(D[j].size()>1&&int(D[j].size())<b){b=D[j].size();i=j;}
  if(i<0){auto C=B;for(int i=0;i<t;i++){C[V[i]]&=~T;for(S q=D[i][0];q;q&=q-1)C[V[i]]|=1ULL<<V[__builtin_ctz(q)];}save(C);return true;}
  for(S p:D[i]){auto Q=D;Q[i]={p};if(self(self,move(Q)))return true;}return false;};
 return rec(rec,move(D));
}
int main(int ac,char**av){K=atoi(av[1]);cap=atoll(av[2]);ifstream f(av[3]);int m;f>>n>>m;for(int i=0,a,b;i<m;i++){f>>a>>b;A[a]|=1ULL<<b;A[b]|=1ULL<<a;E.emplace_back(a,b);touchEdge.push_back((1ULL<<a)|(1ULL<<b));}
 vector<U>base;for(int u=0;u<n;u++)for(int v=0;v<u;v++)if(!(A[u]>>v&1)&&!(A[u]&A[v])){bad.emplace_back(u,v);base.push_back((1ULL<<u)|(1ULL<<v));}
 damage.resize(E.size());for(int i=0;i<(int)E.size();i++){auto[u,w]=E[i];
  for(int orient=0;orient<2;orient++){
   for(int v:ids(A[w]&~(1ULL<<u)))if(!(A[u]>>v&1)&&(A[u]&A[v])==(1ULL<<w)){
    // Removing u-w destroys v's unique two-step witness from u.
    // If v is untouched, a new u-neighbor must be an old neighbor of v,
    // excluding all old u-neighbors (deleted edges cannot be re-added).
    U W=(1ULL<<v)|(A[v]&~A[u]&~(1ULL<<u));damage[i].push_back(W);
   }swap(u,w);
  }}
 vector<int>R;auto dfs=[&](auto&&self,Mask state,U T)->bool{
  if(++nodes>cap){stop=true;return false;}if(!seen.insert(state).second)return false;
  int remaining=K-R.size();vector<U>W;for(U q:base)if(!(T&q))W.push_back(q);for(int e:R)for(U q:damage[e])if(!(T&q))W.push_back(q);
  if(W.empty()){if(repair(T,R))return true;if(!remaining)return false;}
  else if(!remaining){pruned++;return false;}
  // Convert witness vertex sets to possible future removed-edge masks.
  sort(W.begin(),W.end(),[](U a,U b){return __builtin_popcountll(a)<__builtin_popcountll(b);});vector<U>clean;
  for(U w:W){bool ok=true;for(U z:clean)if(!(z&~w)){ok=false;break;}if(ok)clean.push_back(w);}
  vector<vector<int>>L;for(U w:clean){vector<int>Q;for(int i=0;i<(int)E.size();i++)if(!has(state,i)&&(touchEdge[i]&w))Q.push_back(i);if(Q.empty()){pruned++;return false;}L.push_back(move(Q));}
  sort(L.begin(),L.end(),[](auto&a,auto&b){return a.size()<b.size();});
  array<bool,232>used{};int lb=0;for(auto&Q:L){bool h=false;for(int e:Q)if(used[e]){h=true;break;}if(!h){for(int e:Q)used[e]=true;lb++;}}
  if(lb>remaining){pruned++;return false;}
  vector<int>choices;if(L.empty()){for(int i=0;i<(int)E.size();i++)if(!has(state,i))choices.push_back(i);}else choices=L[0];
  for(int e:choices){U next=T|touchEdge[e];if(remaining==1){bool ok=true;for(U w:clean)if(!(w&next)){ok=false;break;}if(!ok)continue;}
   Mask q=state;put(q,e);R.push_back(e);if(self(self,q,next))return true;R.pop_back();if(stop)return false;}
  return false;
 };
 bool found=dfs(dfs,Mask{},0);cout<<(found?"FOUND":stop?"UNKNOWN":"EXACT")<<" nodes "<<nodes<<" seen "<<seen.size()<<" repairs "<<tests<<" CSP "<<csp<<" pruned "<<pruned<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
