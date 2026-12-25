// Exact bounded edge repair by enumerating touched vertices, then solving a
// small row-domain CSP. Proof: outside touched set all incident edges fixed.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using S=uint32_t;
int n,K;array<U,64>A{};vector<pair<int,int>>bad;vector<int>extras;long long total=0,isolated=0,externalFail=0,domainFail=0,cspNodes=0,edgeBound=0;bool found=false,stopped=false;long long cap;auto st=chrono::steady_clock::now();
int pc(S m){return __builtin_popcount(m);}
vector<int>ids(U m){vector<int>v;for(;m;m&=m-1)v.push_back(__builtin_ctzll(m));return v;}
void save(vector<int>const&V,vector<S>const&row){auto B=A;U T=0;for(int u:V)T|=1ULL<<u;for(int i=0;i<(int)V.size();i++){int u=V[i];B[u]&=~T;for(S q=row[i];q;q&=q-1)B[u]|=1ULL<<V[__builtin_ctz(q)];}
 vector<pair<int,int>>E;for(int i=0;i<n;i++){assert(__builtin_popcountll(B[i])==8);U R=B[i]|1ULL<<i;for(U q=B[i];q;q&=q-1){int j=__builtin_ctzll(q);assert(B[j]>>i&1);R|=B[j];if(i<j)E.emplace_back(i,j);}assert(R==((1ULL<<n)-1));}
 ofstream o("answer-vertex-repair.txt");o<<n<<" "<<E.size()<<"\n";for(auto[u,v]:E)o<<u<<" "<<v<<"\n";cout<<"FOUND touched "<<V.size()<<" total "<<total<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
bool test(U T){
 total++;if(total>cap){stopped=true;return false;}auto V=ids(T);int t=V.size();if(t<2)return false;
 vector<S>orig(t);vector<int>d(t);
 for(int i=0;i<t;i++){U N=A[V[i]]&T;if(!N){isolated++;return false;}for(int j=0;j<t;j++)if(N>>V[j]&1)orig[i]|=1u<<j;d[i]=pc(orig[i]);}
 // Edge-cover lower bound: at most K old edges can touch all vertices. For
 // t> K, minimum matching size t-K; use exact small matching recursion.
 if(t>K){
  vector<int8_t>memo(1u<<t,-1);
  auto match=[&](auto&&self,S P)->int{if(!P)return 0;auto&r=memo[P];if(r>=0)return r;int i=__builtin_ctz(P);S R=P&~(1u<<i);int v=self(self,R);for(S q=R&orig[i];q;q&=q-1)v=max(v,1+self(self,R&~(q&-q)));return r=v;};
  if(match(match,(1u<<t)-1)<t-K){edgeBound++;return false;}
 }
 vector<vector<S>>D(t);vector<vector<uint8_t>>fixed(t,vector<uint8_t>(t));int lower=0;
 for(int i=0;i<t;i++){
  int u=V[i];U outside=((1ULL<<n)-1)&~T;vector<S>req;
  for(U q=outside;q;q&=q-1){int v=__builtin_ctzll(q);if((A[u]>>v&1)||(A[u]&A[v]&outside))continue;U R=A[v]&T;S m=0;for(int j=0;j<t;j++)if(R>>V[j]&1)m|=1u<<j;if(!m){externalFail++;return false;}req.push_back(m);}
  sort(req.begin(),req.end(),[](S a,S b){return pc(a)<pc(b);});vector<S>clean;for(S a:req){bool ok=true;for(S b:clean)if((a&b)==b){ok=false;break;}if(ok)clean.push_back(a);}
  int minc=99;
  auto gen=[&](auto&&self,int p,int k,S R)->void{if(!k){if(R==orig[i])return;for(S m:clean)if(!(R&m))return;D[i].push_back(R);minc=min(minc,pc(R&~orig[i]));return;}for(int j=p;j<t;j++)if(j!=i&&t-j>=k)self(self,j+1,k-1,R|(1u<<j));};
  gen(gen,0,d[i],0);if(D[i].empty()){domainFail++;return false;}lower+=minc;if(lower>2*K){domainFail++;return false;}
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
 U endpoints=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!(A[i]>>j&1)&&!(A[i]&A[j])){assert(!(endpoints>>i&1)&&!(endpoints>>j&1));endpoints|=(1ULL<<i)|(1ULL<<j);bad.emplace_back(i,j);}
 for(int i=0;i<n;i++)if(!(endpoints>>i&1))extras.push_back(i);
 cout<<"K "<<K<<" bad matching "<<bad.size()<<" other vertices "<<extras.size()<<endl;
 auto ext=[&](auto&&self,U T,int p,int budget)->bool{if(test(T))return true;if(stopped||!budget)return false;for(int i=p;i<(int)extras.size();i++){if(self(self,T|(1ULL<<extras[i]),i+1,budget-1))return true;if(stopped)return false;}return false;};
 auto gen=[&](auto&&self,int p,U T,int size)->bool{
  if(size+int(bad.size())-p>2*K)return false;
  if(p==(int)bad.size())return ext(ext,T,0,2*K-size);
  auto[a,b]=bad[p];if(self(self,p+1,T|(1ULL<<a),size+1))return true;if(stopped)return false;
  if(self(self,p+1,T|(1ULL<<b),size+1))return true;if(stopped)return false;
  if(self(self,p+1,T|(1ULL<<a)|(1ULL<<b),size+2))return true;return false;
 };
 found=gen(gen,0,0,0);cout<<(found?"FOUND":stopped?"UNKNOWN":"EXACT")<<" sets "<<total<<" isolated "<<isolated<<" edge bound "<<edgeBound<<" external fail "<<externalFail<<" domain fail "<<domainFail<<" CSP nodes "<<cspNodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
