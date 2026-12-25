#include<bits/stdc++.h>
using namespace std;
struct Mask{array<uint64_t,4>a{};bool operator==(Mask const&o)const{return a==o.a;}};
struct H{size_t operator()(Mask const&m)const{size_t h=0;for(auto x:m.a)h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;}};
void setbit(Mask&m,int i){m.a[i/64]|=1ULL<<(i%64);}void flip(Mask&m,int i){m.a[i/64]^=1ULL<<(i%64);}
Mask uni(Mask a,Mask const&b){for(int i=0;i<4;i++)a.a[i]|=b.a[i];return a;}
Mask inter(Mask a,Mask const&b){for(int i=0;i<4;i++)a.a[i]&=b.a[i];return a;}
bool intersect(Mask const&a,Mask const&b){for(int i=0;i<4;i++)if(a.a[i]&b.a[i])return true;return false;}
int cnt(Mask const&a){int n=0;for(auto x:a.a)n+=__builtin_popcountll(x);return n;}
vector<int>ids(Mask const&a){vector<int>V;for(int i=0;i<4;i++)for(uint64_t q=a.a[i];q;q&=q-1)V.push_back(64*i+__builtin_ctzll(q));return V;}
bool bad(int a,int b){return max(__builtin_popcount((unsigned)(a&~b)),__builtin_popcount((unsigned)(b&~a)))<=1;}
using U=unsigned __int128;
int pop128(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int ctz128(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
struct UH{size_t operator()(U x)const{return (uint64_t)x^((uint64_t)(x>>64)*0x9e3779b97f4a7c15ULL);}};
using BM=array<U,16>;
struct Candidate{int w;Mask core;BM block{};int single;};
struct Block{int r;vector<int>W;vector<U>maximal,adj;U full;
  unordered_map<U,pair<uint8_t,U>,UH>memo;
  pair<uint8_t,U> mis(U avail){
    if(!avail)return {0,0};auto it=memo.find(avail);if(it!=memo.end())return it->second;
    int best=-1,v=-1;for(auto q=avail;q;q&=q-1){int u=ctz128(q),d=pop128(adj[u]&avail);if(d<=1){auto p=mis(avail&~(adj[u]|(U(1)<<u)));p.first++;p.second|=U(1)<<u;return memo.emplace(avail,p).first->second;}if(d>best){best=d;v=u;}}
    U part=avail&-avail,seen=0;while(part!=seen){U delta=part&~seen;seen=part;for(auto q=delta;q;q&=q-1)part|=adj[ctz128(q)]&avail;}
    if(part!=avail){auto a=mis(part),b=mis(avail&~part);return memo.emplace(avail,make_pair(a.first+b.first,a.second|b.second)).first->second;}
    auto a=mis(avail&~(U(1)<<v)),b=mis(avail&~(adj[v]|(U(1)<<v)));b.first++;b.second|=U(1)<<v;
    return memo.emplace(avail,a.first>=b.first?a:b).first->second;
  }
  void init(){int n=W.size();full=n==128?~U(0):((U(1)<<n)-1);adj.resize(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j&&bad(W[i],W[j]))adj[i]|=U(1)<<j;assert(mis(full).first==r);}
  pair<uint8_t,U> get(U d){auto p=mis(full&~d);return {uint8_t(r-p.first),p.second};}
  int loss(U d){return get(d).first;}
};
int main(int ac,char**av){int K=atoi(av[1]);long long cap=atoll(av[2]),nodecap=atoll(av[3]);ifstream f("gadget-data.txt");int M,T;f>>M>>T;vector<int>F(M);vector<bool>in(2048);for(int&w:F){f>>w;in[w]=true;}vector<Block>B(T);
 for(auto&b:B){int n,m;f>>n>>b.r>>m;b.W.resize(n);for(int&w:b.W){f>>w;in[w]=true;}b.maximal.resize(m);for(auto&z:b.maximal){uint64_t tmp;f>>tmp;z=tmp;}assert(n<=128);b.init();}
 vector<Candidate>C;unordered_map<Mask,vector<int>,H>I;
 for(int w=0;w<2048;w++)if(!in[w]){Candidate c;c.w=w;for(int i=0;i<M;i++)if(bad(w,F[i]))setbit(c.core,i);c.single=cnt(c.core);for(int j=0;j<T;j++){for(int i=0;i<(int)B[j].W.size();i++)if(bad(w,B[j].W[i]))c.block[j]|=U(1)<<i;c.single+=B[j].loss(c.block[j]);}if(c.single<K){I[c.core].push_back(C.size());C.push_back(c);}}
 sort(C.begin(),C.end(),[](auto&a,auto&b){return a.single>b.single;});
 cout<<"K "<<K<<" candidates "<<C.size()<<" core patterns "<<I.size()<<endl;
 vector<vector<uint8_t>>A(C.size(),vector<uint8_t>(C.size()));for(int i=0;i<(int)C.size();i++)for(int j=0;j<i;j++)A[i][j]=A[j][i]=!bad(C[i].w,C[j].w);
 long long cn=0,root=0;auto t=chrono::steady_clock::now();vector<int>cur;
 vector<uint8_t>touch(C.size());for(int i=0;i<(int)C.size();i++)for(int j=0;j<T;j++)if(C[i].block[j])touch[i]|=1<<j;
 auto save=[&](Mask const&u,BM const&b){vector<int>Z;for(int j=0;j<M;j++)if(!((u.a[j/64]>>(j%64))&1))Z.push_back(F[j]);for(int j=0;j<T;j++){auto z=B[j].get(b[j]).second;for(int i=0;i<(int)B[j].W.size();i++)if(z>>i&1)Z.push_back(B[j].W[i]);}for(int p:cur)Z.push_back(C[p].w);
  assert(Z.size()>=199);for(int i=0;i<(int)Z.size();i++)for(int j=0;j<i;j++)assert(!bad(Z[i],Z[j]));ofstream o("answer-gadget.txt");for(int w:Z){for(int j=10;j>=0;j--)o<<(w>>j&1);o<<"\n";}};
 auto dfs=[&](auto&&self,vector<int> rem,Mask core,Mask twice,BM blocks,uint8_t tb)->bool{
    if(++cn>nodecap)return false;int baseblock=0;for(int j=0;j<T;j++)baseblock+=B[j].loss(blocks[j]);int cost=cnt(core)+baseblock;
    if(cost>=K||cur.size()+rem.size()<=size_t(cost))return false;
    if(twice==core&&cur.size()>size_t(cost)){save(core,blocks);return true;}
    if(cur.size()>=size_t(K))return false;
    // Filter candidates whose immediate union already consumes the budget.
    vector<int> R;R.reserve(rem.size());
    for(int w:rem){int c=cnt(uni(core,C[w].core))+baseblock;if(c>=K)continue;for(unsigned b=touch[w];b;b&=b-1){int j=__builtin_ctz(b);c+=B[j].loss(blocks[j]|C[w].block[j])-B[j].loss(blocks[j]);}if(c<K)R.push_back(w);}
    if(cur.size()+R.size()<=size_t(cost))return false;
    int pivot=-1,mincount=INT_MAX;vector<int> hit;vector<vector<int>> obligations;
    Mask required=core;BM reqblocks=blocks;
    auto add_obligation=[&](vector<int>&L,int p){
      Mask common=C[L[0]].core;BM cb=C[L[0]].block;
      for(int w:L){common=inter(common,C[w].core);for(int j=0;j<T;j++)cb[j]&=C[w].block[j];}
      required=uni(required,common);for(int j=0;j<T;j++)reqblocks[j]|=cb[j];
      if(int(L.size())<mincount){pivot=p;mincount=L.size();hit=L;}
      obligations.push_back(move(L));
    };
    for(int v:ids(core))if(!((twice.a[v/64]>>(v%64))&1)){
      vector<int>L;for(int w:R)if((C[w].core.a[v/64]>>(v%64))&1)L.push_back(w);
      if(L.empty())return false;add_obligation(L,v);
    }
    // A smallest gain cannot lose capacity when any individual outsider is removed.
    // If a selected x uniquely causes a block loss at present, some future outsider
    // must contribute a new deletion to that block with x omitted.
    for(int j=0;j<T;j++)if(B[j].loss(blocks[j])){
      U once=0,multi=0;for(int x:cur){multi|=once&C[x].block[j];once|=C[x].block[j];}
      for(int x:cur){
        if(!(C[x].block[j]&~multi))continue;
        U E=blocks[j]&~(C[x].block[j]&~multi);
        if(B[j].loss(E)==B[j].loss(blocks[j]))continue;
        vector<int>L;for(int w:R)if(C[w].block[j]&~E)L.push_back(w);
        if(L.empty())return false;
        add_obligation(L,M+j);
      }
    }
    int reqcost=cnt(required);for(int j=0;j<T;j++)reqcost+=B[j].loss(reqblocks[j]);if(reqcost>=K)return false;
    // Pairwise disjoint witness sets each require a distinct future outsider.
    if(obligations.size()>1){
      sort(obligations.begin(),obligations.end(),[](auto&a,auto&b){return a.size()<b.size();});
      array<uint64_t,32> used{};int need=0;
      for(auto&L:obligations){bool overlap=false;for(int w:L)if(used[w/64]>>(w%64)&1){overlap=true;break;}
        if(!overlap){need++;for(int w:L)used[w/64]|=1ULL<<(w%64);if(cur.size()+need>size_t(K))return false;}}
    }
    // With no singleton-blocker obligation, a minimal improvement must still be connected
    // through shared core vertices or a common switch block. Choose its first connecting member.
    if(pivot<0)for(int w:R)if(intersect(core,C[w].core)||(tb&touch[w]))hit.push_back(w);
    for(int w:hit){R.erase(find(R.begin(),R.end(),w));
      cur.push_back(w);BM b=blocks;for(int j=0;j<T;j++)b[j]|=C[w].block[j];
      vector<int>V;for(int v:R)if(A[w][v])V.push_back(v);
      if(self(self,V,uni(core,C[w].core),uni(twice,inter(core,C[w].core)),b,tb|touch[w]))return true;cur.pop_back();if(cn>nodecap)return false;
    }
    return false;
 };
 // Canonical least outsider of any inclusion-minimal improving set.
 for(int i=0;i<(int)C.size();i++){
  root++;vector<int>R;for(int v=i+1;v<(int)C.size();v++)if(A[i][v])R.push_back(v);cur={i};
  if(dfs(dfs,R,C[i].core,Mask{},C[i].block,touch[i])){cout<<"FOUND root "<<root<<" nodes "<<cn<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
  if(cn>nodecap){cout<<"UNKNOWN cap root "<<root<<" nodes "<<cn<<endl;return 0;}
  if(root%100==0)cout<<"root "<<root<<" of "<<C.size()<<" nodes "<<cn<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"EXACT roots "<<root<<" nodes "<<cn<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
