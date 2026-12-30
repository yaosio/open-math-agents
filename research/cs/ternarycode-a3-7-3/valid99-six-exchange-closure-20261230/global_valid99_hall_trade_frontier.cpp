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
// Irreducible k-trades (k=4,5) beyond full <k-swap closure.
// For added compatible outsiders A and removed old k-set U, any proper
// nonempty B⊂A with |union blockers(B)|<=|B| permits smaller first
// exchange (pad removed subset within U), then remaining exchange.
// Thus strict Hall expansion on all proper subsets is NECESSARY for
// new k-swap edges. Blocker incidence graph connected, so all possible
// U obtained by iterating connected unions of distinct blocker masks
// of sizes 2..k, discarding unions >k, then exact clique/Hall test.
using U64=uint64_t;
struct Mask{U64 a=0,b=0;bool operator==(const Mask&o)const{return a==o.a&&b==o.b;}};
Mask operator|(Mask a,Mask b){return {a.a|b.a,a.b|b.b};}
Mask operator&(Mask a,Mask b){return {a.a&b.a,a.b&b.b};}
int count(Mask a){return __builtin_popcountll(a.a)+__builtin_popcountll(a.b);}
bool empty(Mask a){return !(a.a|a.b);}
void setbit(Mask&x,int i){if(i<64)x.a|=1ULL<<i;else x.b|=1ULL<<(i-64);}
vector<int> bits(Mask x){vector<int>r;while(x.a){int k=__builtin_ctzll(x.a);x.a&=x.a-1;r.push_back(k);}while(x.b){int k=__builtin_ctzll(x.b);x.b&=x.b-1;r.push_back(64+k);}return r;}
struct MH{size_t operator()(Mask const&m)const noexcept{return m.a*0x9e3779b97f4a7c15ULL^(m.b*0xbf58476d1ce4e5b9ULL);}};
struct H{size_t operator()(Code const&a)const noexcept{uint64_t h=0x9e3779b97f4a7c15ULL;for(int x:a)h=(h^uint64_t(x+1))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);}};
int main(int argc,char**argv){
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)F[i][j]=z%3,z/=3;}
 vector<vector<int>>K(2187);static bool bad[2187][2187];auto hd=[](int x,int y){int d=0;for(int k=0;k<7;k++)d+=F[x][k]!=F[y][k];return d;};
 for(int i=0;i<2187;i++)for(int j=0;j<i;j++)if(hd(i,j)<3){K[i].push_back(j);K[j].push_back(i);bad[i][j]=bad[j][i]=true;}
 auto countword=[&](int w,int s){for(int i=0;i<7;i++)for(int j=0;j<7;j++)N[3*i+F[w][i]][3*j+F[w][j]]+=s;};
 auto setN=[&](const Code&S){memset(N,0,sizeof N);for(int w:S)countword(w,1);};
 ifstream f(argv[1],ios::binary);uint32_t n,done,base,m;long long oldedge;f.read((char*)&n,4);f.read((char*)&done,4);f.read((char*)&base,4);f.read((char*)&oldedge,8);f.read((char*)&m,4);assert(n==done&&base<=n);
 vector<pair<uint32_t,long long>>hist;for(uint32_t i=0;i<m;i++){uint32_t k;long long v;f.read((char*)&k,4);f.read((char*)&v,8);hist.emplace_back(k,v);}
 vector<Code>Q;unordered_set<Code,H>seen,raw;
 for(uint32_t j=0;j<n;j++){Code S;for(int&w:S){uint16_t q;f.read((char*)&q,2);w=q;}assert(is_sorted(S.begin(),S.end())&&S.back()<2187);assert(seen.insert(S).second);raw.insert(S);Q.push_back(S);}assert(f);
 int k=atoi(argv[3]);assert(k>=4&&k<=5);int limit=atoi(argv[4]),secs=atoi(argv[5]),visit=argc>6?atoi(argv[6]):0;vector<Code>newseeds;long long trades=0,hits=0,old=0,cells=0,unions=0;bool cap=false;auto start=chrono::steady_clock::now();
 for(;visit<(int)n;visit++){
  if((int)newseeds.size()>=limit||chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs){cap=true;break;}
  Code S=Q[visit];setN(S);bool in[2187]={};Mask bl[2187];for(int j=0;j<99;j++){int w=S[j];in[w]=true;for(int x:K[w])setbit(bl[x],j);}
  unordered_map<Mask,vector<int>,MH>G;vector<Mask>masks;vector<vector<int>>by(99);
  for(int x=0;x<2187;x++)if(!in[x]){
   int c=count(bl[x]);assert(c>=1);if(c<2||c>k)continue;
   auto [it,z]=G.try_emplace(bl[x]);if(z){int j=masks.size();masks.push_back(bl[x]);for(int a:bits(bl[x]))by[a].push_back(j);}it->second.push_back(x);
  }
  // For k=4, all-size2 irreducible incidence is exactly a 4-cycle:
  // four edges, four old vertices, minimum degree2 and connected.
  // Otherwise at least one mask size3 or4; a size3 must meet another
  // mask expanding its union to4 (any compatible mask of size>=2
  // inside the same 4-set necessarily intersects it).
  unordered_set<Mask,MH>seenU;vector<Mask>U;
  auto push=[&](Mask a){if(seenU.insert(a).second)U.push_back(a);};
  if(k==4){
   array<Mask,99>adj{};
   for(auto a:masks){int c=count(a);if(c==4)push(a);else if(c==3){for(int b:bits(a))for(int j:by[b]){Mask z=a|masks[j];if(count(z)==4)push(z);}}else if(c==2){auto v=bits(a);setbit(adj[v[0]],v[1]);setbit(adj[v[1]],v[0]);}}
   for(int a=0;a<99;a++)for(int b:bits(adj[a]))if(b>a)for(int c:bits(adj[b]))if(c>a&&c!=b){
    for(int d:bits(adj[a]&adj[c]))if(d>a&&d!=b&&d!=c){Mask q;for(int z:{a,b,c,d})setbit(q,z);push(q);}
   }
  }else{
   // With all blocker masks of size2, irreducible Hall incidence is
   // a connected 2-regular graph on k old vertices: a simple k-cycle.
   // For any trade having size>=3 blocker mask, connected union
   // enumeration can start at one such mask (no need size2 starts).
   array<Mask,99>adj{};
   for(auto a:masks){int z=count(a);if(z>=3)push(a);else{auto v=bits(a);setbit(adj[v[0]],v[1]);setbit(adj[v[1]],v[0]);}}
   for(size_t i=0;i<U.size();i++){
    Mask a=U[i];int d=count(a);if(d==k)continue;
    for(int b:bits(a))for(int j:by[b]){Mask z=a|masks[j];int c=count(z);if(c>d&&c<=k)push(z);}
   }
   // Add all simple k-cycles of the size2-blocker graph.
   for(int a=0;a<99;a++){
    Mask init;setbit(init,a);
    auto cycle=[&](auto&&self,int v,Mask used,int len)->void{
     if(len==k){for(int x:bits(adj[v]))if(x==a){push(used);break;}return;}
     for(int w:bits(adj[v]))if(w>a){Mask q;setbit(q,w);if(empty(q&used))self(self,w,used|q,len+1);}
    };cycle(cycle,a,init,1);
   }
  }

  unions+=U.size();
  for(auto a:U)if(count(a)==k){
   auto idx=bits(a);vector<pair<int,Mask>>Z;
   for(int j=0;j<(1<<k);j++)if(__builtin_popcount(j)>=2){Mask q;for(int i=0;i<k;i++)if(j>>i&1)setbit(q,idx[i]);auto it=G.find(q);if(it!=G.end())for(int x:it->second)Z.emplace_back(x,q);}
   if((int)Z.size()<k)continue;cells++;sort(Z.begin(),Z.end(),[](auto&a,auto&b){return a.first<b.first;});
   vector<int>A;array<Mask,32>M{};
   auto dfs=[&](auto&&self,int lo,int t)->void{
    if(t==k){assert(count(M[(1<<k)-1])==k);trades++;Code Q1=S;for(int j=0;j<k;j++)Q1[idx[j]]=A[j];sort(Q1.begin(),Q1.end());
     if(!raw.insert(Q1).second){hits++;return;}for(int j:idx)countword(S[j],-1);for(int w:A)countword(w,1);V.assign(Q1.begin(),Q1.end());Code R=canonical();for(int w:A)countword(w,-1);for(int j:idx)countword(S[j],1);raw.insert(R);if(seen.insert(R).second)newseeds.push_back(R);else old++;return;}
    for(int i=lo;i<=(int)Z.size()-(k-t);i++){
     auto [x,b]=Z[i];bool ok=true;for(int y:A)if(bad[x][y]){ok=false;break;}if(!ok)continue;int p=1<<t;
     for(int j=0;j<p;j++){M[p|j]=M[j]|b;int s=__builtin_popcount((unsigned)(p|j));if(count(M[p|j])<(s==k?k:s+1)){ok=false;break;}}
     if(!ok)continue;A.push_back(x);self(self,i+1,t+1);A.pop_back();
    }
   };dfs(dfs,0,0);
  }
  if(visit%200==199)cout<<"visited "<<visit+1<<" connected unions "<<unions<<" cells "<<cells<<" irreducible "<<k<<"-trades "<<trades<<" new "<<newseeds.size()<<" old "<<old<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<(cap?"CAP":"ALL IRREDUCIBLE HALL TRADES ENUMERATED")<<" k "<<k<<" visited "<<visit<<" unions "<<unions<<" cells "<<cells<<" trades "<<trades<<" new "<<newseeds.size()<<" old "<<old<<" raw hits "<<hits<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 ofstream o(argv[2],ios::binary);uint32_t nn=Q.size()+newseeds.size();o.write((char*)&nn,4);o.write((char*)&done,4);o.write((char*)&base,4);o.write((char*)&oldedge,8);o.write((char*)&m,4);for(auto [k,v]:hist){o.write((char*)&k,4);o.write((char*)&v,8);}for(auto&S:Q)for(int w:S){uint16_t q=w;o.write((char*)&q,2);}for(auto&S:newseeds)for(int w:S){uint16_t q=w;o.write((char*)&q,2);}
}
