// Exact seven-coordinate canonicalization, generalized from independently
// audited five-coordinate refinement. Rule: invariant symbol label
// signatures include counts, axis block and sorted pair marginals to
// other blocks. Exhaust tied axis and symbol permutations only. No cap,
// no fallback: equal keys iff Hamming isometry. Applies to arbitrary
// 100-point sets, including defective near codes.
#include<bits/stdc++.h>
using namespace std;using Code=array<int,99>;int F[2187][7],N[21][21];vector<int>V;long long transforms;
struct Sig{array<int,40>a{};bool operator<(const Sig&o)const{return a<o.a;}bool operator==(const Sig&o)const{return a==o.a;}};
void refine(array<int,21>&lab){
 for(int i=0;i<21;i++)lab[i]=N[i][i];
 while(true){array<Sig,21>S;for(int i=0;i<21;i++){int b=i/3,z=0;S[i].a[z++]=lab[i];array<int,3>own{lab[3*b],lab[3*b+1],lab[3*b+2]};sort(own.begin(),own.end());for(int x:own)S[i].a[z++]=x;
  vector<array<int,6>>O;for(int c=0;c<7;c++)if(c!=b){array<pair<int,int>,3>q;for(int a=0;a<3;a++)q[a]={lab[3*c+a],N[i][3*c+a]};sort(q.begin(),q.end());array<int,6>r;int n=0;for(auto[a,b]:q){r[n++]=a;r[n++]=b;}O.push_back(r);}sort(O.begin(),O.end());for(auto r:O)for(int x:r)S[i].a[z++]=x;assert(z==40);}
  array<int,21>I; iota(I.begin(),I.end(),0);sort(I.begin(),I.end(),[&](int a,int b){return S[a]<S[b];});array<int,21>L;int c=0;for(int i=0;i<21;i++){if(i&&!(S[I[i]]==S[I[i-1]]))c++;L[I[i]]=c;}
  set<int>old(lab.begin(),lab.end());lab=L;if(c+1==(int)old.size())return;
 }
}
Code canonical(){
 array<int,21>lab;refine(lab);array<array<int,3>,7>axis;vector<array<int,3>>map[7];
 for(int j=0;j<7;j++){axis[j]={lab[3*j],lab[3*j+1],lab[3*j+2]};sort(axis[j].begin(),axis[j].end());array<int,3>p{0,1,2};do{bool ok=true;for(int a=0;a<3;a++)if(lab[3*j+p[a]]!=axis[j][a])ok=false;if(ok){array<int,3>m;for(int a=0;a<3;a++)m[p[a]]=a;map[j].push_back(m);}}while(next_permutation(p.begin(),p.end()));assert(!map[j].empty());}
 auto ordered=axis;sort(ordered.begin(),ordered.end());
 // Canonical objective is the sequence of sorted prefix multisets,
 // compared depth by depth, NOT the lex order of final sorted words.
 // Every retained partial state has the exact best prefix history.
 struct State{int used;Code prefix;bool operator<(const State&o)const{return tie(used,prefix)<tie(o.used,o.prefix);}};
 vector<State>layer(1);layer[0].used=0;layer[0].prefix.fill(0);Code best;
 for(int j=0;j<7;j++){
  best.fill(INT_MAX);set<State>next;
  for(auto&S:layer)for(int k=0;k<7;k++)if(!(S.used>>k&1)&&axis[k]==ordered[j])for(auto q:map[k]){
   State T;T.used=S.used|(1<<k);for(int i=0;i<99;i++)T.prefix[i]=3*S.prefix[i]+q[F[V[i]][k]];
   Code key=T.prefix;sort(key.begin(),key.end());if(key<best){best=key;next.clear();}if(key==best)next.insert(move(T));
  }
  assert(!next.empty());layer.assign(next.begin(),next.end());transforms+=layer.size();
 }
 return best;
}
// Direct connected strict-Hall trade enumeration, without enumerating
// all blocker unions. The irreducible blocker graph is connected.
// Root = smallest outsider; at each node try current connected frontier
// in order, excluding earlier siblings in child allowed set. Every
// connected final set has a unique such construction path. Exact pairwise
// compatibility, union budget and strict Hall on all proper subsets are
// checked incrementally. Complete if not capped.
using U64=uint64_t;using B=bitset<2187>;
struct Mask{U64 a=0,b=0;bool operator==(const Mask&o)const{return a==o.a&&b==o.b;}};
struct MH{size_t operator()(Mask const&m)const noexcept{return m.a*0x9e3779b97f4a7c15ULL^(m.b*0xbf58476d1ce4e5b9ULL);}};
Mask operator|(Mask a,Mask b){return {a.a|b.a,a.b|b.b};}
Mask operator&(Mask a,Mask b){return {a.a&b.a,a.b&b.b};}
Mask operator~(Mask a){return {~a.a,~a.b};}
int count(Mask a){return __builtin_popcountll(a.a)+__builtin_popcountll(a.b);}
bool empty(Mask a){return !(a.a|a.b);}
void setbit(Mask&x,int i){if(i<64)x.a|=1ULL<<i;else x.b|=1ULL<<(i-64);}
vector<int> bits(Mask x){vector<int>r;while(x.a){int k=__builtin_ctzll(x.a);x.a&=x.a-1;r.push_back(k);}while(x.b){int k=__builtin_ctzll(x.b);x.b&=x.b-1;r.push_back(64+k);}return r;}
struct H{size_t operator()(Code const&a)const noexcept{uint64_t h=0x9e3779b97f4a7c15ULL;for(int x:a)h=(h^uint64_t(x+1))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);}};
int main(int argc,char**argv){
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)F[i][j]=z%3,z/=3;}
 B K[2187],A[2187],all;static bool bad[2187][2187];auto hd=[](int x,int y){int d=0;for(int k=0;k<7;k++)d+=F[x][k]!=F[y][k];return d;};
 for(int i=0;i<2187;i++){all.set(i);for(int j=0;j<i;j++)if(hd(i,j)<3){K[i].set(j);K[j].set(i);bad[i][j]=bad[j][i]=true;}}
 for(int i=0;i<2187;i++){A[i]=all&~K[i];A[i].reset(i);}
 auto countword=[&](int w,int s){for(int i=0;i<7;i++)for(int j=0;j<7;j++)N[3*i+F[w][i]][3*j+F[w][j]]+=s;};
 auto setN=[&](const Code&S){memset(N,0,sizeof N);for(int w:S)countword(w,1);};
 ifstream f(argv[1],ios::binary);uint32_t n,done,base,m;long long oldedge;f.read((char*)&n,4);f.read((char*)&done,4);f.read((char*)&base,4);f.read((char*)&oldedge,8);f.read((char*)&m,4);assert(n==done&&base<=n);
 vector<pair<uint32_t,long long>>hist;for(uint32_t i=0;i<m;i++){uint32_t k;long long v;f.read((char*)&k,4);f.read((char*)&v,8);hist.emplace_back(k,v);}
 vector<Code>Q;unordered_set<Code,H>seen,raw;for(uint32_t j=0;j<n;j++){Code S;for(int&w:S){uint16_t q;f.read((char*)&q,2);w=q;}assert(is_sorted(S.begin(),S.end())&&S.back()<2187);assert(seen.insert(S).second);raw.insert(S);Q.push_back(S);}assert(f);
 int k=atoi(argv[3]);assert(k>=3&&k<=7);int limit=atoi(argv[4]),secs=atoi(argv[5]),visit=argc>6?atoi(argv[6]):0;vector<Code>newseeds;long long trades=0,hits=0,old=0,nodes=0;bool cap=false;auto start=chrono::steady_clock::now();
 for(;visit<(int)n;visit++){
  if((int)newseeds.size()>=limit||chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs){cap=true;break;}
  Code S=Q[visit];setN(S);B in;Mask bl[2187];array<B,99>by;
  for(int j=0;j<99;j++){int w=S[j];in.set(w);for(size_t x=K[w]._Find_first();x<2187;x=K[w]._Find_next(x))setbit(bl[x],j);}
  B eligible;unordered_map<Mask,B,MH>groups;
  for(int x=0;x<2187;x++)if(!in[x]){int c=count(bl[x]);assert(c>=1);if(c>=2&&c<=k){eligible.set(x);groups[bl[x]].set(x);for(int j:bits(bl[x]))by[j].set(x);}}
  unordered_map<Mask,B,MH>fullpool;
  auto subsetpool=[&](Mask U)->const B&{
   auto it=fullpool.find(U);if(it!=fullpool.end())return it->second;
   B p;auto v=bits(U);for(int z=0;z<(1<<k);z++)if(__builtin_popcount((unsigned)z)>=2){Mask a;for(int j=0;j<k;j++)if(z>>j&1)setbit(a,v[j]);auto q=groups.find(a);if(q!=groups.end())p|=q->second;}
   return fullpool.emplace(U,p).first->second;
  };
  vector<int>V;array<Mask,128>M{};
  auto dfs=[&](auto&&self,B allowed,Mask U,Mask once,int t)->void{
   nodes++;if((nodes&65535)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs){cap=true;return;}if(cap)return;
   if(t==k){assert(count(U)==k&&empty(once));trades++;Code T=S;auto idx=bits(U);for(int j=0;j<k;j++)T[idx[j]]=V[j];sort(T.begin(),T.end());if(!raw.insert(T).second){hits++;return;}
    for(int j:idx)countword(S[j],-1);for(int x:V)countword(x,1);::V.assign(T.begin(),T.end());Code R=canonical();for(int x:V)countword(x,-1);for(int j:idx)countword(S[j],1);raw.insert(R);if(seen.insert(R).second)newseeds.push_back(R);else old++;return;}
   if(count(U)==k)allowed&=subsetpool(U);
   if(allowed.count()<size_t(k-t))return;
   for(int j:bits(once))if((allowed&by[j]).none())return;
   // Only tight preceding proper Hall subsets can constrain a new word.
   vector<Mask>tight;int p=1<<t;
   for(int j=1;j<p;j++){int s=__builtin_popcount((unsigned)j);if(s+1==k)continue;if(count(M[j])==s+1)tight.push_back(M[j]);}
   B frontier;for(int j:bits(U))frontier|=by[j];frontier&=allowed;
   for(size_t v=frontier._Find_first();v<2187;v=frontier._Find_next(v)){
    allowed.reset(v);Mask z=U|bl[v];if(count(z)>k)continue;bool ok=true;
    for(Mask q:tight)if(empty(bl[v]&~q)){ok=false;break;}if(!ok)continue;
    for(int j=0;j<p;j++)M[p|j]=M[j]|bl[v];
    Mask once1=(once&~bl[v])|(bl[v]&~U);
    V.push_back(v);self(self,allowed&A[v],z,once1,t+1);V.pop_back();if(cap)return;
   }
  };
  B allowed=eligible;
  for(size_t v=eligible._Find_first();v<2187;v=eligible._Find_next(v)){
   allowed.reset(v);V={int(v)};M[1]=bl[v];dfs(dfs,allowed&A[v],bl[v],bl[v],1);if(cap)break;
  }
  if(cap)break;
  if(visit%100==99)cout<<"visited "<<visit+1<<" nodes "<<nodes<<" irreducible "<<k<<"-trades "<<trades<<" new "<<newseeds.size()<<" old "<<old<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<(cap?"CAP":"ALL CONNECTED HALL TRADES ENUMERATED")<<" k "<<k<<" visited "<<visit<<" nodes "<<nodes<<" trades "<<trades<<" new "<<newseeds.size()<<" old "<<old<<" raw hits "<<hits<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 ofstream o(argv[2],ios::binary);uint32_t nn=Q.size()+newseeds.size();o.write((char*)&nn,4);o.write((char*)&done,4);o.write((char*)&base,4);o.write((char*)&oldedge,8);o.write((char*)&m,4);for(auto [k,v]:hist){o.write((char*)&k,4);o.write((char*)&v,8);}for(auto&S:Q)for(int w:S){uint16_t q=w;o.write((char*)&q,2);}for(auto&S:newseeds)for(int w:S){uint16_t q=w;o.write((char*)&q,2);}
}
