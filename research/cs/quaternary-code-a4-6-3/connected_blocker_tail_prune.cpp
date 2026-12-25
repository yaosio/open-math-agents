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
 
 cout<<"raw candidates "<<raw<<" unique patterns "<<m<<" peeled "<<peeled<<endl;

 // Exact inverted capacity index: each blocker pattern stored under
 // its lexicographically first triple. Query one bucket per triple
 // of U, and check all remaining bits, so no false counting.
 assert(M<=128);
 vector<vector<int>> TI(M*M*M);vector<int>small;
 for(int p=0;p<m;p++)if(Pats[p].live){auto v=Pats[p].ids;sort(v.begin(),v.end());if(v.size()<3)small.push_back(p);else TI[(v[0]*M+v[1])*M+v[2]].push_back(p);}
 auto get_eligible=[&](Mask const&u,vector<int>*words){vector<int>v;for(int i=0;i<2;i++)for(uint64_t q=u.a[i];q;q&=q-1)v.push_back(64*i+__builtin_ctzll(q));int count=0;
 auto test=[&](int p){if(subset(Pats[p].B,u)){count+=Pats[p].words.size();if(words)words->insert(words->end(),Pats[p].words.begin(),Pats[p].words.end());}};
 for(int p:small)test(p);
 for(int i=0;i<(int)v.size();i++)for(int j=i+1;j<(int)v.size();j++)for(int k=j+1;k<(int)v.size();k++)for(int p:TI[(v[i]*M+v[j])*M+v[k]])test(p);
 return count;};

 struct Key{uint64_t a,b;bool operator==(Key const&o)const{return a==o.a&&b==o.b;}};
 struct KeyH{size_t operator()(Key const&k)const{return k.a^(k.b*0x9e3779b97f4a7c15ULL);}};
 unordered_set<Key,KeyH> fail;long long cachehits=0;
 auto deficient_capacity=[&](Mask const&u){Key x{u.a[0],u.a[1]};if(fail.count(x)){cachehits++;return true;}if(get_eligible(u,nullptr)<=K){if(fail.size()<2000000)fail.insert(x);return true;}return false;};
 unordered_map<Key,vector<pair<uint16_t,uint16_t>>,KeyH> N1;
 for(int p=0;p<m;p++)if(Pats[p].live){auto b=Pats[p].B;for(int r:Pats[p].ids){Mask u=b;u.a[r/64]^=1ULL<<(r%64);N1[{u.a[0],u.a[1]}].push_back({(uint16_t)r,(uint16_t)Pats[p].words.size()});}}

 struct Missing2{uint8_t a,b;uint16_t c;};
 unordered_map<Key,vector<Missing2>,KeyH> N2;
 for(int p=0;p<m;p++)if(Pats[p].live){auto b=Pats[p].B;auto const&V=Pats[p].ids;for(int i=0;i<(int)V.size();i++)for(int j=i+1;j<(int)V.size();j++){int r=V[i],t=V[j];Mask u=b;u.a[r/64]^=1ULL<<(r%64);u.a[t/64]^=1ULL<<(t%64);if(r>t)swap(r,t);N2[{u.a[0],u.a[1]}].push_back({(uint8_t)r,(uint8_t)t,(uint16_t)Pats[p].words.size()});}}
 cout<<"one-missing index "<<N1.size()<<" two-missing index "<<N2.size()<<endl;

 // Prune entire saturated AND near-saturated support masks before
 // insertion/dominance. Exact capacity of every extension with <=2
 // additional blockers; no gain of any size can contain a failed mask.
 unordered_map<Key,bool,KeyH> tailmemo;long long tailPre=0,tailAdd=0,tailHits=0,tailQueries=0;
 auto tail_viable=[&](Mask const&u){
  int sz=u.count(),r=K-sz;if(r>2)return true;if(r==0)return !deficient_capacity(u);
  Key key{u.a[0],u.a[1]};auto q=tailmemo.find(key);if(q!=tailmemo.end()){tailHits++;return q->second;}
  tailQueries++;int base=get_eligible(u,nullptr);bool result=base>sz;
  if(!result){
   vector<int>ids;for(int a=0;a<2;a++)for(uint64_t q=u.a[a];q;q&=q-1)ids.push_back(64*a+__builtin_ctzll(q));
   int delta[128]{},pairdelta[128][128]{};Mask b;unsigned prev=0;int bestPair=0;
   for(unsigned j=0;j<(1u<<sz);j++){unsigned gray=j^(j>>1);if(j){int v=ids[__builtin_ctz(gray^prev)];b.a[v/64]^=1ULL<<(v%64);}prev=gray;Key key{b.a[0],b.a[1]};
    auto it=N1.find(key);if(it!=N1.end())for(auto [r,c]:it->second)if(!(u.a[r/64]>>(r%64)&1))delta[r]+=c;
    if(r==2){auto jt=N2.find(key);if(jt!=N2.end())for(auto z:jt->second)if(!(u.a[z.a/64]>>(z.a%64)&1)&&!(u.a[z.b/64]>>(z.b%64)&1))bestPair=max(bestPair,pairdelta[z.a][z.b]+=z.c);}
   }
   vector<int>rem;int top=0,second=0;for(int w=0;w<M;w++)if(!(u.a[w/64]>>(w%64)&1)){rem.push_back(w);if(delta[w]>=top){second=top;top=delta[w];}else second=max(second,delta[w]);}
   if(base+top>sz+1)result=true;
   if(!result&&r==2&&base+top+second+bestPair>sz+2)
    for(int i=0;!result&&i<(int)rem.size();i++)for(int j=i+1;j<(int)rem.size();j++){int a=rem[i],b=rem[j];if(base+delta[a]+delta[b]+pairdelta[a][b]>sz+2){result=true;break;}}
  }
  if(tailmemo.size()<1000000)tailmemo.emplace(key,result);return result;
 };
 long long earlyPre=0,earlyAdd=0;
 auto start=chrono::steady_clock::now();
 auto yespair=[&](int p,int q){for(int a:Pats[p].words)for(int c:Pats[q].words)if(a!=c&&dist(a,c)>=d)return true;return false;};
 vector<vector<Mask>>SUP(M);vector<unordered_set<Mask,Hash>>SUPSet(M);long long totalPairs=0,totalSupport=0,rawSupport=0;
 for(int v=0;v<M;v++)if(Sym.empty()||rep[v]==v){
  auto&L=loc[v];unordered_set<Mask,Hash>raw;for(size_t i=0;i<L.size();i++)for(size_t j=i;j<L.size();j++){int p=L[i],q=L[j];Mask u=merge(Pats[p].B,Pats[q].B);if(u.count()>K)continue;totalPairs++;if(raw.count(u))continue;if(!tail_viable(u)){if(u.count()==K)earlyPre++;else tailPre++;continue;}if(yespair(p,q))raw.insert(u);}
  rawSupport+=raw.size();vector<Mask>U(raw.begin(),raw.end());sort(U.begin(),U.end(),[](Mask const&a,Mask const&b){return a.count()<b.count();});

  vector<vector<int>> DIdx(M*M*M);vector<int>DSmall;
  for(auto&u:U){
   vector<int>ids;for(int a=0;a<2;a++)for(uint64_t q=u.a[a];q;q&=q-1){int j=64*a+__builtin_ctzll(q);if(j!=v)ids.push_back(j);}
   bool dom=false;for(int p:DSmall)if(subset(SUP[v][p],u)){dom=true;break;}
   for(int i=0;!dom&&i<(int)ids.size();i++)for(int j=i+1;!dom&&j<(int)ids.size();j++)for(int k=j+1;!dom&&k<(int)ids.size();k++)
    for(int p:DIdx[(ids[i]*M+ids[j])*M+ids[k]])if(subset(SUP[v][p],u)){dom=true;break;}
   if(!dom){int p=SUP[v].size();SUP[v].push_back(u);SUPSet[v].insert(u);if(ids.size()<3)DSmall.push_back(p);else DIdx[(ids[0]*M+ids[1])*M+ids[2]].push_back(p);}
  }totalSupport+=SUP[v].size();cout<<"root blocker "<<v<<" raw support "<<raw.size()<<" minimal "<<SUP[v].size()<<endl;
 }
 cout<<"precomputed compatible-pair choices "<<totalPairs<<" raw support "<<rawSupport<<" minimal "<<totalSupport<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 unordered_set<Mask,Hash>seen;vector<Mask>Q;auto add=[&](Mask b){if(seen.count(b))return;if(!tail_viable(b)){if(b.count()==K)earlyAdd++;else tailAdd++;return;}b=canonical(b);if(seen.insert(b).second)Q.push_back(b);};
 for(int b=0;b<M;b++)if(Sym.empty()||rep[b]==b)for(auto&p:SUP[b])add(p);
 vector<int>stamp(m,0);long long deficient=0,closed=0;int hist[32]{};

 // Use the same exact inverted triple trick for the support masks
 // of a given root. A contained support necessarily has its first
 // three non-root blockers in the query; test the rest by subset.
 vector<vector<vector<int>>> SI(M);vector<vector<int>> SSI(M);vector<int>minSUP(M,999);
 for(int v=0;v<M;v++)if(!SUP[v].empty()){
  SI[v].resize(M*M*M);
  for(int p=0;p<(int)SUP[v].size();p++){auto w=SUP[v][p];minSUP[v]=min(minSUP[v],w.count());vector<int>ids;
   for(int a=0;a<2;a++)for(uint64_t q=w.a[a];q;q&=q-1){int j=64*a+__builtin_ctzll(q);if(j!=v)ids.push_back(j);}
   if(ids.size()<3)SSI[v].push_back(p);else SI[v][(ids[0]*M+ids[1])*M+ids[2]].push_back(p);
  }
 }
 auto contains_support=[&](int v,Mask const&u){
  if(u.count()<minSUP[v])return false;
  for(int p:SSI[v])if(subset(SUP[v][p],u))return true;
  vector<int>ids;for(int a=0;a<2;a++)for(uint64_t q=u.a[a];q;q&=q-1){int j=64*a+__builtin_ctzll(q);if(j!=v)ids.push_back(j);}
  for(int i=0;i<(int)ids.size();i++)for(int j=i+1;j<(int)ids.size();j++)for(int k=j+1;k<(int)ids.size();k++)
   for(int p:SI[v][(ids[i]*M+ids[j])*M+ids[k]])if(subset(SUP[v][p],u))return true;
  return false;};

 // At the penultimate budget, only one more blocker can be deleted.
 // Index each pattern under B minus one blocker, recording that blocker.
 // Submask query of U simultaneously computes all candidate capacities
 // for U+r, avoiding separate support searches for every r.
 long long tail2=0,tail2viable=0;
 long long penultimate=0,penEdges=0;
 for(size_t h=0;h<Q.size();h++){
  if((long long)h>=cap||Q.size()>(size_t)cap*3){cout<<"UNKNOWN union cap expanded "<<h<<" pending "<<Q.size()-h<<endl;break;}Mask b=Q[h];int sz=b.count();unions++;hist[sz]++;vector<int>ids;for(int i=0;i<8;i++)for(uint64_t q=b.a[i];q;q&=q-1)ids.push_back(64*i+__builtin_ctzll(q));
  if(sz==K){vector<int>E;int c=get_eligible(b,&E);if(c<=K){capacity++;continue;}cliqueCalls++;if(clique(E,K+1)){save(b);cout<<"IMPROVEMENT saturated "<<K<<endl;return 0;}continue;}


  if(sz+2==K){tail2++;vector<int>E;int base=get_eligible(b,&E);if(base>sz){cliqueCalls++;if(clique(E,sz+1)){save(b);cout<<"IMPROVEMENT tail2 base "<<sz<<endl;return 0;}}
   int delta[128]{},pairdelta[128][128]{};Mask u;unsigned prev=0;
   for(unsigned j=0;j<(1u<<sz);j++){unsigned gray=j^(j>>1);if(j){int v=ids[__builtin_ctz(gray^prev)];u.a[v/64]^=1ULL<<(v%64);}prev=gray;
    Key key{u.a[0],u.a[1]};
    auto it=N1.find(key);if(it!=N1.end())for(auto [r,c]:it->second)if(!(b.a[r/64]>>(r%64)&1))delta[r]+=c;
    auto jt=N2.find(key);if(jt!=N2.end())for(auto z:jt->second)if(!(b.a[z.a/64]>>(z.a%64)&1)&&!(b.a[z.b/64]>>(z.b%64)&1))pairdelta[z.a][z.b]+=z.c;}
   vector<int>rem;for(int r=0;r<M;r++)if(!(b.a[r/64]>>(r%64)&1))rem.push_back(r);
   for(int r:rem)if(base+delta[r]>sz+1){Mask v=b;v.set(r);vector<int>E;get_eligible(v,&E);cliqueCalls++;if(clique(E,sz+2)){save(v);cout<<"IMPROVEMENT tail2 one "<<sz+1<<endl;return 0;}}
   for(int i=0;i<(int)rem.size();i++)for(int j=i+1;j<(int)rem.size();j++){int r=rem[i],t=rem[j];if(base+delta[r]+delta[t]+pairdelta[r][t]>K){Mask v=b;v.set(r);v.set(t);add(v);tail2viable++;}}
   continue;
  }
  if(sz+1==K){penultimate++;vector<int>E;int base=get_eligible(b,&E);if(base>sz){cliqueCalls++;if(clique(E,sz+1)){save(b);cout<<"IMPROVEMENT penultimate "<<sz<<endl;return 0;}}
   int delta[128]{};Mask u;unsigned prev=0;
   for(unsigned j=0;j<(1u<<sz);j++){unsigned gray=j^(j>>1);if(j){int v=ids[__builtin_ctz(gray^prev)];u.a[v/64]^=1ULL<<(v%64);}prev=gray;
    auto it=N1.find({u.a[0],u.a[1]});if(it!=N1.end())for(auto [r,c]:it->second)if(!(b.a[r/64]>>(r%64)&1))delta[r]+=c;}
   for(int r=0;r<M;r++)if(!(b.a[r/64]>>(r%64)&1)&&base+delta[r]>K){Mask v=b;v.set(r);add(v);penEdges++;}
   continue;
  }
  bool needs=false;vector<Mask>choices;
  for(int j:ids){Mask u=b;int v=j;if(!Sym.empty()){v=rep[j];int g=toSym[j][0];u={};for(int k:ids)u.set(Sym[g][k]);}
   if(contains_support(v,u))continue;
   if(sz==K){needs=true;choices.clear();break;}
   vector<Mask>next;unordered_set<Mask,Hash>unique;
   if(sz+1==K&&(size_t(M-sz)*(1ULL<<sz)<SUP[v].size()*2ULL)){
    for(int i=0;i<M;i++)if(!(u.a[i/64]>>(i%64)&1)){Mask w=u;w.set(i);if(contains_support(v,w))next.push_back(w);}
   }else for(auto&p:SUP[v]){Mask w=merge(u,p);if(w.count()<=K&&unique.insert(w).second)next.push_back(w);}
   if(!needs||next.size()<choices.size()){needs=true;choices=move(next);}if(choices.empty())break;
  }
  if(needs){deficient++;if(choices.empty()){supportPrune++;continue;}supportCalls++;sort(choices.begin(),choices.end(),[](auto&a,auto&b){return a.count()<b.count();});vector<Mask>min;for(auto&u:choices){bool dom=false;for(auto&v:min)if(subset(v,u)){dom=true;break;}if(!dom)min.push_back(u);}for(auto&u:min)add(u);supportBranches+=min.size();continue;}
  closed++;vector<int>eligible;vector<Mask>expand;int scan=0;for(int j:ids)scan+=loc[j].size();
  auto accept=[&](int p){auto&z=Pats[p];if(z.live)eligible.insert(eligible.end(),z.words.begin(),z.words.end());};
  if(sz==K&&sz<20&&(1u<<sz)<(unsigned)scan){Mask sub;unsigned prev=0;for(unsigned j=1;j<(1u<<sz);j++){unsigned gray=j^(j>>1);int v=ids[__builtin_ctz(gray^prev)];sub.a[v/64]^=1ULL<<(v%64);prev=gray;auto it=index.find(sub);if(it!=index.end())accept(it->second);}}
  else for(int v:ids)for(int p:loc[v])if(stamp[p]!=(int)h+1){stamp[p]=h+1;auto&z=Pats[p];if(subset(z.B,b))accept(p);else if(sz<K){Mask u=merge(b,z.B);if(u.count()<=K)expand.push_back(u);}}
  if(eligible.size()<=size_t(sz))capacity++;else{cliqueCalls++;if(clique(eligible,sz+1)){save(b);cout<<"IMPROVEMENT removals "<<sz<<" unions "<<unions<<endl;return 0;}checked++;}
  for(auto&u:expand)add(u);
 }
 cout<<"closed "<<closed<<" deficient "<<deficient<<endl;
cout<<"tail viability pre "<<tailPre<<" add "<<tailAdd<<" queries "<<tailQueries<<" hits "<<tailHits<<endl;cout<<"tail2 masks "<<tail2<<" viable extensions "<<tail2viable<<endl;cout<<"penultimate masks "<<penultimate<<" viable extensions "<<penEdges<<endl;cout<<"capacity rejection cache "<<fail.size()<<" hits "<<cachehits<<endl;cout<<"capacity early preprocess "<<earlyPre<<" early add "<<earlyAdd<<endl;cout<<"DONE? "<<(unions==(long long)Q.size()?"EXACT":"UNKNOWN")<<" unions "<<unions<<" capacity "<<capacity<<" degree "<<degree<<" canon calls "<<canonCalls<<" canon maps "<<canonMaps<<" support prune "<<supportPrune<<" support calls "<<supportCalls<<" support branches "<<supportBranches<<" avoided expansions "<<supportAvoided<<" clique calls "<<cliqueCalls<<" clique nodes "<<cliqueNodes<<" hist";for(int i=1;i<=K;i++)cout<<" "<<i<<":"<<hist[i];cout<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
