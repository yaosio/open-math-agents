// Cumulative exact near-code repair: after dropping either defect endpoint,
// seek a compatible transversal-matroid circuit against the 99-word parent.
// Each circuit of size k has k-1 blockers and every blocker is hit >=2.
// Any Hall-deficient partial clique immediately supplies a genuine improvement.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using L=uint64_t;constexpr int N=2187;unsigned F[N];bool bad[N][N];int old[99],r,n,words,seconds;auto start=chrono::steady_clock::now();
struct Cand{int w;U m;};vector<Cand>C;vector<vector<L>>adj,B;vector<vector<int>>primary,secondary;vector<int>prim0,singletons;vector<int>chosen,ans;U ansmask;uint64_t nodes,removed,hallchecks,hallhits,frontcuts,forced,covercuts,cavities,cavhits,cavnodes,matcalls,matprune,matremoved,cavityTests;bool capped=false;int matlimit=0;
struct Hash{size_t operator()(U x)const{return L(x)*0x9e3779b97f4a7c15ULL^(L(x>>64)*0x517cc1b727220a95ULL);}};unordered_set<U,Hash>dead,deadCore;uint64_t cores=0,corehits=0,coreprune=0,coretests=0;
int low(U x){return L(x)?__builtin_ctzll(L(x)):64+__builtin_ctzll(L(x>>64));}int pop(U x){return __builtin_popcountll(L(x))+__builtin_popcountll(L(x>>64));}
int hd(int a,int b){unsigned z=F[a]^F[b];return __builtin_popcount((z|(z>>1))&0x5555);}
bool bit(const vector<L>&P,int i){return P[i/64]>>(i%64)&1;}void drop(vector<L>&P,int i){P[i/64]&=~(L(1)<<(i%64));}
int size(const vector<L>&P){int a=0;for(L x:P)a+=__builtin_popcountll(x);return a;}
int first(const vector<L>&P){for(int j=0;j<(int)P.size();j++)if(P[j])return 64*j+__builtin_ctzll(P[j]);return -1;}
void output(vector<int>ch,U mask){ans=move(ch);ansmask=mask;}
bool hall(){
 ++hallchecks;int mate[99];fill(mate,mate+99,-1);int k=chosen.size();
 auto aug=[&](auto&&self,int i,U&seen)->bool{for(U q=C[chosen[i]].m&~seen;q;q&=q-1){int j=low(q);if(seen>>j&1)continue;seen|=U(1)<<j;if(mate[j]<0||self(self,mate[j],seen)){mate[j]=i;return true;}}return false;};
 for(int i=0;i<k;i++){U seen=0;if(!aug(aug,i,seen)){
  // Alternating reachable left set from this unmatched row has fewer
  // neighbors than rows: all reached right vertices matched to reached left.
  bool left[20]={};left[i]=true;queue<int>q;q.push(i);U block=0;
  while(!q.empty()){int a=q.front();q.pop();for(U x=C[chosen[a]].m&~block;x;x&=x-1){int j=low(x);if(block>>j&1)continue;block|=U(1)<<j;assert(mate[j]>=0);if(!left[mate[j]])left[mate[j]]=true,q.push(mate[j]);}}
  vector<int>ch;for(int j=0;j<k;j++)if(left[j])ch.push_back(chosen[j]);assert(pop(block)<(int)ch.size());output(ch,block);++hallhits;return true;
 }}
 return false;
}
void checktime(uint64_t n){if((n&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds)throw 1;}
bool clique(vector<L>P,int need,vector<int>&ch){checktime(++cavnodes);if(!need)return true;if(size(P)<need)return false;vector<int>v,c;auto u=P;int k=0;
 while(first(u)>=0){++k;auto z=u;while(first(z)>=0){int i=first(z);v.push_back(i);c.push_back(k);drop(z,i);drop(u,i);for(int j=0;j<words;j++)z[j]&=~adj[i][j];}}
 for(int i=(int)v.size()-1;i>=0;i--){if(c[i]<need)return false;int a=v[i];if(!bit(P,a))continue;auto q=P;for(int j=0;j<words;j++)q[j]&=adj[a][j];ch.push_back(a);if(clique(q,need-1,ch))return true;ch.pop_back();drop(P,a);}return false;
}
bool cavity(U mask){if(dead.count(mask)){++cavhits;return false;}++cavities;vector<L>P(words,0);int live=0;
 // Each candidate has at least one old blocker; put it in exactly one
 // primary-blocker bucket. A cavity can only contain candidates whose
 // primary is in the deletion mask, reducing the scan by a factor ~99/r.
 for(U q=mask;q;q&=q-1)for(int i:primary[low(q)]){++cavityTests;if(!(C[i].m&~mask)){P[i/64]|=L(1)<<(i%64);++live;}}
 if(cavities<=100){vector<L>Q(words,0);for(int i=0;i<n;i++)if(!(C[i].m&~mask))Q[i/64]|=L(1)<<(i%64);assert(Q==P);}
 if(live<=pop(mask)){if(dead.size()<2000000)dead.insert(mask);return false;}
 vector<int>ch;if(clique(P,pop(mask)+1,ch)){output(ch,mask);return true;}if(dead.size()<2000000)dead.insert(mask);return false;}

// At one blocker below the budget, reuse a single candidate scan
// for all possible extra blockers. Base + group size is an exact cheap
// upper bound; only feasible cardinalities reach clique search.
bool groupedCore(U mask){
 if(deadCore.count(mask)){++corehits;return false;}++cores;
 vector<L>base(words,0);array<vector<int>,99>extra;int nb=0;
 auto visit=[&](int i){++coretests;U x=C[i].m&~mask;if(!x){base[i/64]|=L(1)<<(i%64);++nb;}else if(pop(x)==1)extra[low(x)].push_back(i);};
 for(U q=mask;q;q&=q-1){int j=low(q);for(int i:primary[j])visit(i);for(int i:secondary[j])if(!(mask>>prim0[i]&1))visit(i);}
 for(int i:singletons)if(!(mask>>prim0[i]&1))visit(i);
 if(!dead.count(mask)){
  ++cavities;vector<int>ch;if(nb>pop(mask)&&clique(base,pop(mask)+1,ch)){output(ch,mask);return true;}
  if(dead.size()<2000000)dead.insert(mask);
 }
 for(int j=0;j<99;j++)if(!(mask>>j&1)&&!extra[j].empty()){
  if(nb+int(extra[j].size())<r){++coreprune;continue;}
  U full=mask|(U(1)<<j);if(dead.count(full)){++cavhits;continue;}
  auto P=base;for(int i:extra[j])P[i/64]|=L(1)<<(i%64);vector<int>ch;++cavities;
  if(clique(P,r,ch)){output(ch,full);return true;}if(dead.size()<2000000)dead.insert(full);
 }
 if(deadCore.size()<2000000)deadCore.insert(mask);return false;
}
// Fundamental circuits of a maximum-matched transversal basis
// give exact matroid connected components. Any minimal deficiency circuit
// containing chosen rows stays in one such component.
bool componentFilter(vector<L>&P){
 ++matcalls;vector<int>R=chosen;for(int j=0;j<words;j++)for(L q=P[j];q;q&=q-1)R.push_back(64*j+__builtin_ctzll(q));
 int m=R.size(),k=chosen.size();int mate[99];fill(mate,mate+99,-1);
 vector<int>basis(m,0),par(m),sz(m,1);iota(par.begin(),par.end(),0);
 auto find=[&](auto&&self,int x)->int{return par[x]==x?x:par[x]=self(self,par[x]);};
 auto unite=[&](int a,int b){a=find(find,a);b=find(find,b);if(a==b)return;if(sz[a]<sz[b])swap(a,b);par[b]=a;sz[a]+=sz[b];};
 auto aug=[&](auto&&self,int i,U&seen)->bool{for(U q=C[R[i]].m&~seen;q;q&=q-1){int j=low(q);if(seen>>j&1)continue;seen|=U(1)<<j;if(mate[j]<0||self(self,mate[j],seen)){mate[j]=i;return true;}}return false;};
 for(int i=0;i<m;i++){U seen=0;basis[i]=aug(aug,i,seen);if(i<k)assert(basis[i]);}
 for(int i=0;i<m;i++)if(!basis[i]){
  vector<bool>seen(m);seen[i]=1;vector<int>q{i};U rights=0;
  for(int z=0;z<(int)q.size();z++)for(U b=C[R[q[z]]].m&~rights;b;b&=b-1){int j=low(b);if(rights>>j&1)continue;rights|=U(1)<<j;assert(mate[j]>=0);int v=mate[j];unite(i,v);if(!seen[v])seen[v]=1,q.push_back(v);}
 }
 int c=find(find,0);for(int i=1;i<k;i++)if(find(find,i)!=c){++matprune;return false;}
 bool dependent=false;for(int i=0;i<m;i++)if(find(find,i)==c&&!basis[i])dependent=true;
 if(!dependent){++matprune;return false;}
 for(int i=k;i<m;i++)if(find(find,i)!=c){drop(P,R[i]);++matremoved;}
 return true;
}
bool dfs(vector<L>P,U mask,U once){
 checktime(++nodes);int k=chosen.size();
 if(pop(mask)<k){output(chosen,mask);return true;}
 if(k>=2&&hall())return true;
 if(k>=r||pop(mask)>=r)return false;
 if(k&&pop(mask)>=r-2){
  // A circuit completion must lie inside one transversal-matroid
  // component even at a tight cavity. The cavity may find a different
  // circuit, but that circuit is explored in its own prefix branch.
  if(matlimit>0&&k>=2&&size(P)<=4*matlimit){
   for(int j=0;j<words;j++)for(L q=P[j];q;q&=q-1){int i=64*j+__builtin_ctzll(q);if(pop(mask|C[i].m)>=r)drop(P,i);}
   if(size(P)<=matlimit&&!componentFilter(P))return false;
  }
  if(pop(mask)==r-1)return cavity(mask);
  return groupedCore(mask);
 }
 // Preserve all potentially minimal circuit completions within budget.
 for(int j=0;j<words;j++)for(L q=P[j];q;q&=q-1){int i=64*j+__builtin_ctzll(q);if(pop(mask|C[i].m)>=r)drop(P,i);}
 if(k+size(P)<=pop(mask))return false;
 if(matlimit>0&&k>=2&&size(P)<=matlimit&&!componentFilter(P))return false;

 int best=-1,bn=INT_MAX;vector<pair<int,int>>req;
 for(U q=once;q;q&=q-1){int d=low(q),z=0;for(int j=0;j<words;j++)z+=__builtin_popcountll(P[j]&B[d][j]);if(!z)return false;req.emplace_back(z,d);if(z<bn)bn=z,best=d;}
 if(best>=0){sort(req.begin(),req.end());vector<L>seen(words,0);int lb=0;for(auto [z,d]:req){bool disj=true;for(int j=0;j<words;j++)if(seen[j]&P[j]&B[d][j]){disj=false;break;}if(disj){lb++;for(int j=0;j<words;j++)seen[j]|=P[j]&B[d][j];}}if(k+lb>r){covercuts++;return false;}}
 vector<L>Q(words,0);if(best>=0){forced++;for(int j=0;j<words;j++)Q[j]=P[j]&B[best][j];}
 else if(k){for(U q=mask;q;q&=q-1)for(int j=0;j<words;j++)Q[j]|=P[j]&B[low(q)][j];if(first(Q)<0){frontcuts++;return false;}}
 else Q=P;
 // Prefer smaller new blocker increments; each sibling rules out
 // preceding branches only among the mandatory frontier.
 vector<pair<int,int>>order;for(int j=0;j<words;j++)for(L q=Q[j];q;q&=q-1){int i=64*j+__builtin_ctzll(q);order.emplace_back(pop(C[i].m&~mask),i);}sort(order.begin(),order.end());
 for(auto [cost,i]:order){if(!bit(P,i))continue;auto Z=P;for(int j=0;j<words;j++)Z[j]&=adj[i][j];U m=C[i].m;chosen.push_back(i);
  if(dfs(Z,mask|m,(once&~m)|(m&~mask)))return true;chosen.pop_back();drop(P,i);
 }
 return false;
}
void solveparent(vector<int>W){
 copy(W.begin(),W.end(),old);bool in[N]={};for(int w:W)in[w]=true;C.clear();chosen.clear();dead.clear();deadCore.clear();
 for(int i=0;i<N;i++)if(!in[i]){U m=0;for(int j=0;j<99;j++)if(bad[i][old[j]])m|=U(1)<<j;if(!m){cout<<"ANSWER";for(int w:W)cout<<" "<<w;cout<<" "<<i<<"\n";exit(0);}if(pop(m)<r)C.push_back({i,m});}
 n=C.size();words=(n+63)/64;primary.assign(99,{});secondary.assign(99,{});prim0.resize(n);singletons.clear();int frequency[99]={};for(auto x:C)for(U q=x.m;q;q&=q-1)frequency[low(q)]++;
 for(int i=0;i<n;i++){int best=-1,second=-1;for(U q=C[i].m;q;q&=q-1){int j=low(q);if(best<0||frequency[j]<frequency[best]){second=best;best=j;}else if(second<0||frequency[j]<frequency[second])second=j;}assert(best>=0);primary[best].push_back(i);prim0[i]=best;if(second>=0)secondary[second].push_back(i);else singletons.push_back(i);}
adj.assign(n,vector<L>(words));B.assign(99,vector<L>(words));
 for(int i=0;i<n;i++){for(U q=C[i].m;q;q&=q-1)B[low(q)][i/64]|=L(1)<<(i%64);for(int j=i+1;j<n;j++)if(!bad[C[i].w][C[j].w]&&pop(C[i].m|C[j].m)<r){adj[i][j/64]|=L(1)<<(j%64);adj[j][i/64]|=L(1)<<(i%64);}}
 vector<L>P(words,~L(0));if(n%64)P.back()=(L(1)<<(n%64))-1;
 while(true){vector<int>d;for(int i=0;i<n;i++)if(bit(P,i)){for(U q=C[i].m;q;q&=q-1){bool ok=false;for(int j=0;j<words;j++)if(P[j]&B[low(q)][j]&adj[i][j]){ok=true;break;}if(!ok){d.push_back(i);break;}}}if(d.empty())break;for(int i:d)drop(P,i);removed+=d.size();}
 if(dfs(P,0,0)){vector<int>Q;for(int j=0;j<99;j++)if(!(ansmask>>j&1))Q.push_back(old[j]);for(int i:ans)Q.push_back(C[i].w);assert(Q.size()>=100);Q.resize(100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(!bad[Q[i]][Q[j]]);cout<<"ANSWER";for(int w:Q)cout<<" "<<w;cout<<"\n";exit(0);}
}
int main(int ac,char**av){r=atoi(av[1]);seconds=atoi(av[2]);if(ac>3)matlimit=atoi(av[3]);assert(r>=1&&r<=19);for(int i=0;i<N;i++){int q=i;for(int j=0;j<7;j++)F[i]|=(q%3)<<(2*j),q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++)bad[i][j]=hd(i,j)<3;
 vector<int>W(100);bool seen[N]={};for(int&i:W){cin>>i;assert(i>=0&&i<N&&!seen[i]);seen[i]=true;}vector<int>ep;int nb=0;for(int i=0;i<100;i++)for(int j=0;j<i;j++)if(bad[W[i]][W[j]])ep={i,j},nb++;assert(nb==1&&ep.size()==2);
 start=chrono::steady_clock::now();try{for(int e:ep){auto Q=W;Q.erase(Q.begin()+e);solveparent(Q);}cout<<"UNSAT";}catch(int){cout<<"CAP";}
 cout<<" radius "<<r<<" nodes "<<nodes<<" hallchecks "<<hallchecks<<" hallhits "<<hallhits<<" peel "<<removed<<" forced "<<forced<<" frontier "<<frontcuts<<" cover "<<covercuts<<" cavities "<<cavities<<" hits "<<cavhits<<" cavitynodes "<<cavnodes<<" matcalls "<<matcalls<<" matprune "<<matprune<<" matremoved "<<matremoved<<" cavitytests "<<cavityTests<<" cores "<<cores<<" corehits "<<corehits<<" coreprune "<<coreprune<<" coretests "<<coretests<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
