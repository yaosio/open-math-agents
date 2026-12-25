// Exact connected-blocker-union augmentation search. Enumerates only
// unions of blocker sets of mutually incidence-connected candidates.
#include<bits/stdc++.h>
using namespace std;
struct Mask{array<uint64_t,8>a{};bool operator==(Mask const&o)const{return a==o.a;}void set(int p){a[p/64]|=1ULL<<(p%64);}int count()const{int n=0;for(auto x:a)n+=__builtin_popcountll(x);return n;}};
struct Hash{size_t operator()(Mask const&m)const{size_t h=0;for(auto x:m.a)h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;}};
Mask merge(Mask a,Mask const&b){for(int i=0;i<8;i++)a.a[i]|=b.a[i];return a;}
bool subset(Mask const&a,Mask const&b){for(int i=0;i<8;i++)if(a.a[i]&~b.a[i])return false;return true;}
int dist(int a,int b){unsigned x=a^b;return __builtin_popcount((x|(x>>1))&0x5555);}
int n,d,M,K;long long cap,canonCalls=0,canonMaps=0;vector<vector<uint16_t>>Sym,toSym;vector<int>rep;
void init_sym(string path){ifstream f(path);int g,m;f>>g>>m;assert(m==M&&g>0);Sym.resize(g,vector<uint16_t>(M));for(auto&a:Sym){vector<int>seen(M);for(auto&x:a){int y;f>>y;assert(y>=0&&y<M&&!seen[y]++);x=y;}}rep.resize(M);toSym.resize(M);for(int i=0;i<M;i++){int r=M;for(auto&a:Sym)r=min(r,(int)a[i]);rep[i]=r;for(int j=0;j<g;j++)if(Sym[j][i]==r)toSym[i].push_back(j);}cout<<"symmetry group "<<g<<" blocker orbits "<<count_if(rep.begin(),rep.end(),[i=0](int x)mutable{return x==i++;})<<endl;}
Mask canonical(Mask const&b){if(Sym.empty())return b;canonCalls++;int r=M;vector<int>ids;for(int i=0;i<8;i++)for(uint64_t q=b.a[i];q;q&=q-1){int v=64*i+__builtin_ctzll(q);ids.push_back(v);r=min(r,rep[v]);}if(ids.empty())return b;Mask best;best.a.fill(~0ULL);
 for(int i:ids)if(rep[i]==r)for(int g:toSym[i]){canonMaps++;Mask m;for(int j:ids)m.set(Sym[g][j]);if(m.a<best.a)best=m;}return best;}
vector<int>C;struct P{Mask B;vector<int>words,ids;bool live=true;};vector<P>Pats;vector<int>loc[512];
long long unions=0,checked=0,capacity=0,degree=0,cliqueCalls=0,cliqueNodes=0,supportPrune=0,supportCalls=0,supportBranches=0,supportAvoided=0;vector<int>winner;
bool clique(vector<int>const&W,int t){int z=W.size();vector<vector<uint8_t>>A(z,vector<uint8_t>(z));for(int i=0;i<z;i++)for(int j=0;j<i;j++)A[i][j]=A[j][i]=dist(W[i],W[j])>=d;
 if(z==t){for(int i=0;i<z;i++)for(int j=0;j<i;j++)if(!A[i][j])return false;winner=W;return true;}
 vector<int>Q(z),cur;iota(Q.begin(),Q.end(),0);vector<int>deg(z);for(int i=0;i<z;i++)deg[i]=accumulate(A[i].begin(),A[i].end(),0);sort(Q.begin(),Q.end(),[&](int a,int b){return deg[a]>deg[b];});
 auto dfs=[&](auto&&self,vector<int>P)->bool{cliqueNodes++;if((int)(P.size()+cur.size())<t)return false;vector<int>ord,color;for(int c=1;!P.empty();c++){vector<int>next,cls;for(int w:P){bool ok=true;for(int v:cls)if(A[w][v]){ok=false;break;}if(ok){cls.push_back(w);ord.push_back(w);color.push_back(c);}else next.push_back(w);}P.swap(next);}
 for(int i=ord.size()-1;i>=0;i--){if((int)cur.size()+color[i]<t)return false;int v=ord[i];cur.push_back(v);if(cur.size()==size_t(t)){winner.clear();for(int w:cur)winner.push_back(W[w]);return true;}vector<int>R;for(int j=0;j<i;j++)if(A[v][ord[j]])R.push_back(ord[j]);if(self(self,R))return true;cur.pop_back();}return false;};
 return dfs(dfs,Q);}
void save(Mask const&B){vector<int>A;for(int i=0;i<M;i++)if(!(B.a[i/64]>>(i%64)&1))A.push_back(C[i]);A.insert(A.end(),winner.begin(),winner.end());assert(A.size()==size_t(M+1));for(int i=0;i<(int)A.size();i++)for(int j=0;j<i;j++)assert(dist(A[i],A[j])>=d);ofstream f("answer-"+to_string(n)+"-"+to_string(d)+"-union.txt");for(int w:A){for(int i=0;i<n;i++)f<<(w>>(2*i)&3);f<<"\n";}}
int main(int ac,char**av){ifstream f(av[1]);int orig;f>>n>>d>>M>>orig;K=atoi(av[2]);cap=atoll(av[3]);assert(K<=orig&&M<=512);C.resize(M);for(auto&w:C)f>>w;if(ac>4)init_sym(av[4]);string line;getline(f,line);unordered_map<Mask,int,Hash>index;int raw=0;
 while(getline(f,line)){istringstream r(line);int w,p,c=0;Mask b;vector<int>ids;if(!(r>>w))continue;while(r>>p){b.set(p);ids.push_back(p);c++;}if(c>K)continue;if(!c){winner={w};save(b);cout<<"IMPROVEMENT direct"<<endl;return 0;}raw++;auto [it,ins]=index.emplace(b,Pats.size());if(ins){P z;z.B=b;z.ids=ids;Pats.push_back(z);}Pats[it->second].words.push_back(w);}
 int m=Pats.size(),cnt[512]{};for(int p=0;p<m;p++)for(int b:Pats[p].ids){loc[b].push_back(p);cnt[b]+=Pats[p].words.size();}
 deque<int>leaves;for(int i=0;i<M;i++)if(cnt[i]==1)leaves.push_back(i);int peeled=0;while(!leaves.empty()){int b=leaves.front();leaves.pop_front();if(cnt[b]!=1)continue;for(int p:loc[b])if(Pats[p].live){Pats[p].live=false;peeled+=Pats[p].words.size();for(int j:Pats[p].ids){cnt[j]-=Pats[p].words.size();if(cnt[j]==1)leaves.push_back(j);}}}
 for(int i=0;i<M;i++){auto&v=loc[i];v.erase(remove_if(v.begin(),v.end(),[&](int p){return !Pats[p].live;}),v.end());}
 cout<<"raw candidates "<<raw<<" unique patterns "<<m<<" peeled "<<peeled<<endl;unordered_set<Mask,Hash>seen;vector<Mask>Q;auto add=[&](Mask b){if(seen.count(b))return;b=canonical(b);if(seen.insert(b).second)Q.push_back(b);};for(auto&p:Pats)if(p.live)add(p.B);vector<int>stamp(m,0);auto start=chrono::steady_clock::now();
 int hist[16]{};for(size_t h=0;h<Q.size();h++){if((long long)h>=cap||Q.size()>(size_t)cap*3){cout<<"UNKNOWN union cap expanded "<<h<<" pending "<<Q.size()-h<<endl;break;}Mask b=Q[h];int sz=b.count();unions++;hist[sz]++;vector<int>eligible,ids,eligibleP,possible;vector<Mask>expand;int support[512]{},scan=0;for(int i=0;i<8;i++)for(uint64_t q=b.a[i];q;q&=q-1){int v=64*i+__builtin_ctzll(q);ids.push_back(v);scan+=loc[v].size();}
 auto accept=[&](int p){auto&z=Pats[p];if(!z.live)return;eligibleP.push_back(p);possible.push_back(p);eligible.insert(eligible.end(),z.words.begin(),z.words.end());for(int j:z.ids)support[j]+=z.words.size();};
 if(sz==K&&sz<20&&(1<<sz)<scan){Mask sub;unsigned prev=0;for(unsigned j=1;j<(1u<<sz);j++){unsigned gray=j^(j>>1);int v=ids[__builtin_ctz(gray^prev)];sub.a[v/64]^=1ULL<<(v%64);prev=gray;auto it=index.find(sub);if(it!=index.end())accept(it->second);}}
 else for(int v:ids)for(int p:loc[v])if(stamp[p]!=(int)h+1){stamp[p]=h+1;auto&z=Pats[p];if(subset(z.B,b))accept(p);else if(sz<K){Mask u=merge(b,z.B);if(u.count()<=K){possible.push_back(p);expand.push_back(u);}}}
 if(eligible.size()<=size_t(sz))capacity++;else {bool ok=true;for(int j:ids)if(support[j]<2)ok=false;if(!ok)degree++;else {cliqueCalls++;if(clique(eligible,sz+1)){save(b);cout<<"IMPROVEMENT removals "<<sz<<" unions "<<unions<<endl;return 0;}checked++;}}
 if(sz>=K||expand.empty())continue;
 auto pair_ok=[&](int p,int q){for(int a:Pats[p].words)for(int c:Pats[q].words)if(a!=c&&dist(a,c)>=d)return true;return false;};
 int choose=-1;vector<int>chosen;
 for(int j:ids){
  vector<int>E;for(int p:eligibleP)if(Pats[p].B.a[j/64]>>(j%64)&1)E.push_back(p);
  bool ok=false;for(size_t x=0;x<E.size()&&!ok;x++)for(size_t y=x;y<E.size();y++)if(pair_ok(E[x],E[y])){ok=true;break;}
  if(ok)continue;
  vector<int>P;for(int p:possible)if(Pats[p].B.a[j/64]>>(j%64)&1)P.push_back(p);
  if(choose<0||P.size()<chosen.size()){choose=j;chosen=move(P);}
 }
 if(choose>=0&&chosen.size()<=500){supportCalls++;vector<Mask>branches;unordered_set<Mask,Hash>unique;
  for(size_t i=0;i<chosen.size();i++)for(size_t j=i;j<chosen.size();j++){int p=chosen[i],q=chosen[j];Mask u=merge(merge(b,Pats[p].B),Pats[q].B);if(u.count()>K||u==b||!pair_ok(p,q))continue;if(unique.insert(u).second)branches.push_back(u);}
  if(branches.empty()){supportPrune++;supportAvoided+=expand.size();continue;}
  if(branches.size()<=1000){sort(branches.begin(),branches.end(),[](Mask const&a,Mask const&b){return a.count()<b.count();});vector<Mask>min;
    for(auto&u:branches){bool dom=false;for(auto&v:min)if(subset(v,u)){dom=true;break;}if(!dom)min.push_back(u);}
    for(auto&u:min)add(u);supportBranches+=min.size();supportAvoided+=expand.size()>min.size()?expand.size()-min.size():0;continue;}
 }
 for(auto&u:expand)add(u);
 }
 cout<<"DONE? "<<(unions==(long long)Q.size()?"EXACT":"UNKNOWN")<<" unions "<<unions<<" capacity "<<capacity<<" degree "<<degree<<" canon calls "<<canonCalls<<" canon maps "<<canonMaps<<" support prune "<<supportPrune<<" support calls "<<supportCalls<<" support branches "<<supportBranches<<" avoided expansions "<<supportAvoided<<" clique calls "<<cliqueCalls<<" clique nodes "<<cliqueNodes<<" hist";for(int i=1;i<=K;i++)cout<<" "<<i<<":"<<hist[i];cout<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
