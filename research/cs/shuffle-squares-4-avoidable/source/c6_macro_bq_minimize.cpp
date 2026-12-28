// Bounded-lead avoidance on exact 40-type reversal macro grammar.
// Precompute all single-queue transitions over a complete macro.
#include <bits/stdc++.h>
using namespace std;using Bits=vector<uint64_t>;
struct Hash{size_t operator()(const Bits&s)const{uint64_t h=0;for(auto x:s)h=(h^x)*0x9e3779b97f4a7c15ULL;return h;}};
struct Res{bool bad=false;vector<int>end;};
struct Mac{int d;string w;Bits bad,fresh;vector<vector<int>>next;vector<int>path,perm,inv;};
int main(int argc,char**argv){
 int K=argc>1?atoi(argv[1]):5,cap=argc>2?atoi(argv[2]):100000;vector<int>off(K+2),pw(K+1,1);
 for(int k=1;k<=K;k++){pw[k]=pw[k-1]*4;off[k+1]=off[k]+pw[k];}
 int Q=off[K+1],W=(Q+63)/64;vector<array<int,4>>push(Q),pop(Q);
 for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++)for(int c=0;c<4;c++){int i=off[l]+q;push[i][c]=l<K?off[l+1]+q+c*pw[l]:-1;pop[i][c]=(q&3)!=c?-1:l==1?-2:off[l-1]+(q>>2);}
 auto bit=[](Bits&b,int i){b[i>>6]|=1ULL<<(i&63);};
 vector<Mac>M;ifstream f("/tmp/shuffle4-c6macro.log");string line;
 while(getline(f,line))if(line.rfind("TYPE ",0)==0){istringstream in(line);string tag,w;int j,d;in>>tag>>j>>d>>w;assert(j==(int)M.size());M.push_back({d,w,{},{},{},{},{},{}});}
 assert(M.size()==40);
 struct Node{array<int,4>child;int parent=-1,c=-1;Node(){child.fill(-1);}};
 vector<Node>T{Node()};vector<int>lens(Q+1),codes(Q+1);
 for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++){lens[off[l]+q]=l;codes[off[l]+q]=q;}
 for(auto&m:M){
  int v=0;m.path.push_back(v);for(char c:m.w){int k=c-'0';if(T[v].child[k]<0){int z=T.size();T[v].child[k]=z;T.emplace_back();T[z].parent=v;T[z].c=k;}v=T[v].child[k];m.path.push_back(v);}
  m.perm.resize(Q+1);m.inv.resize(Q+1);m.perm[Q]=m.inv[Q]=Q;
  for(int l=1;l<=K;l++)for(int q=0;q<pw[l];q++){int x=q,z=0;for(int j=0;j<l;j++){int c=x&3;int a=c==0?0:1+(m.d-c+300)%3;z|=a<<(2*j);x>>=2;}m.perm[off[l]+q]=off[l]+z;m.inv[off[l]+z]=off[l]+q;}
 }
 int U=Q+1;vector<char>good((size_t)T.size()*U);deque<int>todo;
 auto mark=[&](int v,int q){int i=v*U+q;if(!good[i]){good[i]=1;todo.push_back(i);}};
 for(int v=0;v<(int)T.size();v++)mark(v,Q);
 while(!todo.empty()){
  int i=todo.front();todo.pop_front();int v=i/U,q=i%U;
  if(v==0){for(auto&m:M)mark(m.path.back(),m.inv[q]);}
  else{int c=T[v].c,u=T[v].parent,l=lens[q],x=codes[q];if(l<K)mark(u,off[l+1]+c+4*x);if(l&&((x>>(2*(l-1)))&3)==c)mark(u,l==1?Q:off[l-1]+x%pw[l-1]);}
 }
 cout<<"macro trie "<<T.size()<<" good "<<count(good.begin(),good.end(),1)<<" / "<<good.size()<<endl;
 for(auto&m:M){
  auto&perm=m.perm;
  vector<Res>A(Q),B(Q);for(int q=0;q<Q;q++)if(good[perm[q]])A[q].end={perm[q]};
  for(int i=(int)m.w.size()-1;i>=0;i--){int c=m.w[i]-'0';for(int q=0;q<Q;q++){
   int a=push[q][c],b=pop[q][c];auto&z=B[q];if(!good[m.path[i]*U+q]){z.bad=false;z.end.clear();continue;}z.bad=(b==-2)||(a>=0&&A[a].bad)||(b>=0&&A[b].bad);z.end.clear();
   if(!z.bad){if(a>=0&&b>=0)set_union(A[a].end.begin(),A[a].end.end(),A[b].end.begin(),A[b].end.end(),back_inserter(z.end));else if(a>=0)z.end=A[a].end;else if(b>=0)z.end=A[b].end;}
  }A.swap(B);}
  m.bad.assign(W,0);m.next.resize(Q);for(int q=0;q<Q;q++){if(A[q].bad)bit(m.bad,q);else m.next[q]=move(A[q].end);}
  Bits S(W),bitsNext(W);int pos=0;for(char ch:m.w){int c=ch-'0';assert(!(S[c>>6]>>(c&63)&1));pos++;fill(bitsNext.begin(),bitsNext.end(),0);auto keep=[&](int q){if(q>=0&&good[m.path[pos]*U+q])bit(bitsNext,q);};keep(c);for(int i=0;i<W;i++){auto x=S[i];while(x){int j=__builtin_ctzll(x);x&=x-1;int q=i*64+j,a=push[q][c],b=pop[q][c];keep(a);keep(b);}}S.swap(bitsNext);}
  m.fresh.assign(W,0);for(int i=0;i<W;i++){auto x=S[i];while(x){int j=__builtin_ctzll(x);x&=x-1;bit(m.fresh,perm[64*i+j]);}}
 }
 cout<<"prepared "<<M.size()<<" types, "<<Q<<" queues"<<endl;
 // Restrict future macro choices to the exact two-macro overlap language.
 int Msize=M.size();vector<vector<int>>allowed(Msize),pred(Msize);ifstream pf("/tmp/shuffle4-c6pairs.txt");int x,y;
 while(pf>>x>>y){allowed[x].push_back(y);pred[y].push_back(x);}
 vector<vector<vector<int>>> revQ(Msize,vector<vector<int>>(Q));
 for(int m=0;m<Msize;m++)for(int q=0;q<Q;q++)for(int z:M[m].next[q])revQ[m][z].push_back(q);
 vector<char>pgood((size_t)Msize*Q);deque<int>pq;
 auto pm=[&](int p,int q){int i=p*Q+q;if(!pgood[i]){pgood[i]=1;pq.push_back(i);}};
 for(int p=0;p<Msize;p++)for(int m:allowed[p])for(int i=0;i<W;i++){uint64_t b=M[m].bad[i];while(b){int j=__builtin_ctzll(b);b&=b-1;pm(p,64*i+j);}}
 while(!pq.empty()){int i=pq.front();pq.pop_front();int m=i/Q,z=i%Q;for(int p:pred[m])for(int q:revQ[m][z])pm(p,q);}
 cout<<"pair coaccessible "<<count(pgood.begin(),pgood.end(),1)<<" / "<<pgood.size()<<endl;
 for(int m=0;m<Msize;m++){for(int q=0;q<Q;q++)if(!pgood[m*Q+q])M[m].fresh[q>>6]&=~(1ULL<<(q&63));
  for(auto&l:M[m].next)l.erase(remove_if(l.begin(),l.end(),[&](int q){return !pgood[m*Q+q];}),l.end());}
 // Sparse sorted sets, stored exactly once; hash collisions checked literally.
 struct State{int prev;vector<uint16_t>q;bool operator==(const State&b)const{return prev==b.prev&&q==b.q;}};
 if(Q>65535){cout<<"queue index too large"<<endl;return 0;}
 auto hstate=[](const State&s){uint64_t h=s.prev+0x123456789abcULL;for(auto x:s.q)h=(h^x)*0x9e3779b97f4a7c15ULL;return h;};
 unordered_multimap<uint64_t,int>id;vector<State>S;vector<vector<pair<int,int>>>G;uint64_t sumq=0,maxq=0;
 auto get=[&](State b){uint64_t h=hstate(b);auto[a,z]=id.equal_range(h);for(auto i=a;i!=z;i++)if(S[i->second]==b)return i->second;
 int i=S.size();sumq+=b.q.size();maxq=max(maxq,(uint64_t)b.q.size());id.emplace(h,i);S.push_back(move(b));G.emplace_back();return i;};
 vector<vector<uint16_t>>fresh(Msize);for(int m=0;m<Msize;m++)for(int i=0;i<W;i++){auto x=M[m].fresh[i];while(x){int k=__builtin_ctzll(x);x&=x-1;fresh[m].push_back(64*i+k);}}
 get({Msize,{}});vector<int>markq(Q,-1);int stamp=0;
 for(int i=0;i<(int)S.size();i++){
  State q=S[i];vector<int>choices;if(q.prev==Msize){for(int m=0;m<Msize;m++)choices.push_back(m);}else choices=allowed[q.prev];
  for(int m:choices){auto&z=M[m];bool good=true;for(int v:q.q)if(z.bad[v>>6]>>(v&63)&1){good=false;break;}if(!good)continue;
   vector<uint16_t>out;stamp++;auto mark=[&](int v){if(markq[v]!=stamp){markq[v]=stamp;out.push_back(v);}};
   for(int v:fresh[m])mark(v);for(int v:q.q)for(int r:z.next[v])mark(r);
   sort(out.begin(),out.end());int dst=get({m,move(out)});G[i].push_back({m,dst});
  }
  if(S.size()>cap){cout<<"CAP "<<S.size()<<" processed "<<i<<" meanQ "<<double(sumq)/S.size()<<" maxQ "<<maxq<<endl;return 0;}
 }
 cout<<"meanQ "<<double(sumq)/S.size()<<" maxQ "<<maxq<<endl;
 int n=S.size();vector<vector<int>>r(n);vector<int>deg(n),rank(n);todo.clear();uint64_t E=0;
 for(int i=0;i<n;i++){for(auto [m,j]:G[i]){r[j].push_back(i);deg[i]++;E++;}if(!deg[i])todo.push_back(i);}
 int removed=0;while(!todo.empty()){int i=todo.front();todo.pop_front();removed++;for(int j:r[i]){rank[j]=max(rank[j],rank[i]+1);if(!--deg[j])todo.push_back(j);}}
 cout<<"K "<<K<<" states "<<n<<" edges "<<E<<" live "<<n-removed;if(removed==n)cout<<" max macros "<<rank[0];cout<<endl;
 // Exact recurrent SCC core, then deterministic partial-DFA quotient by
 // equality of all finite continuation languages.
 vector<char>seen(n);vector<int>ord,comp(n,-1),sizes;
 for(int i=0;i<n;i++)if(!seen[i]){vector<pair<int,int>>st{{i,0}};seen[i]=1;while(!st.empty()){auto&[v,k]=st.back();if(k<(int)G[v].size()){int u=G[v][k++].second;if(!seen[u]){seen[u]=1;st.emplace_back(u,0);}}else{ord.push_back(v);st.pop_back();}}}
 reverse(ord.begin(),ord.end());for(int i:ord)if(comp[i]<0){int c=sizes.size(),s=0;vector<int>st{i};comp[i]=c;while(!st.empty()){int v=st.back();st.pop_back();s++;for(int u:r[v])if(comp[u]<0){comp[u]=c;st.push_back(u);}}sizes.push_back(s);}
 vector<int>live;uint64_t EE=0;set<int>cycles;
 for(int i=0;i<n;i++){int d=0;for(auto[m,j]:G[i])if(comp[i]==comp[j])d++;if(d){live.push_back(i);EE+=d;cycles.insert(comp[i]);}}
 cout<<"SCC states "<<live.size()<<" edges "<<EE<<" components "<<cycles.size()<<endl;
 struct AH{size_t operator()(const array<int,40>&a)const{uint64_t h=0;for(int x:a)h=(h^x)*0x9e3779b97f4a7c15ULL;return h;}};
 vector<int>cl(n,-1),next(n,-1);for(int i:live)cl[i]=0;int nc=1;
 for(int it=0;it<100;it++){
  unordered_map<array<int,40>,int,AH>sig;sig.reserve(live.size());
  for(int i:live){array<int,40>a{};for(auto[m,j]:G[i])if(comp[i]==comp[j])a[m]=cl[j]+1;
   auto [p,fresh]=sig.emplace(a,sig.size());next[i]=p->second;}
  int count=sig.size();cout<<"refine "<<it<<" classes "<<count<<endl;cl.swap(next);
  if(count==nc){cout<<"MINIMIZED "<<count<<endl;break;}nc=count;
 }

}
