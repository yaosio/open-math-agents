// Exact recoloring-aware exchange search: contradiction supports are
// necessary hitting-set constraints for inserting a residual word.
#define main recolor_original_main
#include "recolor_search.cpp"
#undef main
#include "rollback_recolor.h"
struct M{array<uint64_t,4>a{};bool operator==(M const&o)const{return a==o.a;}};
struct MH{size_t operator()(M const&m)const{size_t h=0;for(auto x:m.a)h^=x+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;}};
void put(M&m,int i){m.a[i/64]|=1ULL<<(i%64);}
M uni(M a,M const&b){for(int i=0;i<4;i++)a.a[i]|=b.a[i];return a;}void flip(M&m,int i){m.a[i/64]^=1ULL<<(i%64);}
bool hit(M const&a,M const&b){for(int i=0;i<4;i++)if(a.a[i]&b.a[i])return true;return false;}
bool sub(M const&a,M const&b){for(int i=0;i<4;i++)if(a.a[i]&~b.a[i])return false;return true;}
int cnt(M const&m){int z=0;for(auto x:m.a)z+=__builtin_popcountll(x);return z;}
vector<int> ids(M const&m){vector<int>z;for(int i=0;i<4;i++)for(auto q=m.a[i];q;q&=q-1)z.push_back(i*64+__builtin_ctzll(q));return z;}
int main(int ac,char**av){
 int coord=atoi(av[1]),K=atoi(av[2]);long long cap=atoll(av[3]);mt19937 rng(293);
 for(int x=0;x<N;x++){for(int i=0;i<10;i++)if(x>>i&1){downward[x].push_back(x^(1<<i));for(int j=0;j<10;j++)if(!(x>>j&1))sw[x].push_back(x^(1<<i)^(1<<j));}else inc[x].push_back(x|(1<<i));}
 State init;ifstream f("baseline-198.txt");string w;while(f>>w){int a=stoi(w,nullptr,2),x=(a&((1<<coord)-1))|((a>>(coord+1))<<coord);init.add(x);}assert(build(init));
 array<int,N>index,parent,depth;index.fill(-1);parent.fill(-1);for(int i=0;i<(int)init.V.size();i++)index[init.V[i]]=i;
 // A spanning swap tree for each component furnishes concrete parity paths.
 for(int v:init.V)if(parent[v]<0){parent[v]=v;depth[v]=0;vector<int>Q={v};for(size_t i=0;i<Q.size();i++){int x=Q[i];for(int y:sw[x])if(init.in[y]&&parent[y]<0){parent[y]=x;depth[y]=depth[x]+1;Q.push_back(y);}}}
 auto path=[&](int a,int b){assert(init.comp[a]==init.comp[b]);M m;while(depth[a]>depth[b]){put(m,index[a]);a=parent[a];}while(depth[b]>depth[a]){put(m,index[b]);b=parent[b];}while(a!=b){put(m,index[a]);put(m,index[b]);a=parent[a];b=parent[b];}put(m,index[a]);return m;};
 vector<vector<array<int,3>>>pins(init.components);
 for(int a:init.V)for(int b:inc[a])if(init.in[b]){pins[init.comp[a]].push_back({a,b,0});pins[init.comp[b]].push_back({b,a,1});}
 // For supports surviving all initial paths, recompute the induced
 // swap/containment graph and branch on a fresh contradiction path.
 long long dynamicBuilds=0;
 auto dynamic=[&](int x,int side,M const&removed)->optional<M>{
  dynamicBuilds++;State z=init;for(int i:ids(removed))z.del(init.V[i]);assert(build(z));
  vector<pair<int,int>>req;for(int y:sw[x])if(z.in[y])req.emplace_back(y,1-side);
  for(int y:inc[x])if(z.in[y]){if(side==1){M m;put(m,index[y]);return m;}else req.emplace_back(y,1);}
  for(int y:downward[x])if(z.in[y]){if(side==0){M m;put(m,index[y]);return m;}else req.emplace_back(y,0);}
  optional<M>best;
  auto offer=[&](M m){if(!best||cnt(m)<cnt(*best))best=m;};
  // A shortest swap path is a concrete parity witness.
  auto shortest=[&](int a,int b){array<int,N>P;P.fill(-1);P[a]=a;vector<int>Q{a};for(size_t j=0;j<Q.size()&&P[b]<0;j++)for(int v:sw[Q[j]])if(z.in[v]&&P[v]<0){P[v]=Q[j];Q.push_back(v);}
   assert(P[b]>=0);M m;for(int v=b;;v=P[v]){put(m,index[v]);if(v==a)break;}return m;};
  for(int i=0;i<(int)req.size();i++){auto[y,c]=req[i];int comp=z.comp[y],p=c^z.par[y];
   if(z.pin[comp]>=0&&z.pin[comp]!=p){
    // Locate a surviving containment pin in this component; both endpoints
    // are needed in the contradiction certificate.
    for(int a:z.V)for(int b:inc[a])if(z.in[b]){
     if(z.comp[a]==comp&&(z.par[a]^0)!=p){M m=shortest(y,a);put(m,index[b]);offer(m);}
     if(z.comp[b]==comp&&(z.par[b]^1)!=p){M m=shortest(y,b);put(m,index[a]);offer(m);}
    }
   }
   for(int j=0;j<i;j++){auto[v,d]=req[j];if(z.comp[v]==comp&&(z.par[v]^d)!=p)offer(shortest(y,v));}
  }
  return best;
 };
 unordered_map<M,vector<int>,MH>I;long long supportNodes=0;auto start=chrono::steady_clock::now();
 for(int x=0;x<N;x++)if(!init.in[x]){
  unordered_set<M,MH>supports;
  for(int side=0;side<2;side++){
   vector<M>W;vector<pair<int,int>>req;
   for(int y:sw[x])if(init.in[y])req.emplace_back(y,1-side);
   for(int y:inc[x])if(init.in[y]){if(side==1){M m;put(m,index[y]);W.push_back(m);}else req.emplace_back(y,1);}
   for(int y:downward[x])if(init.in[y]){if(side==0){M m;put(m,index[y]);W.push_back(m);}else req.emplace_back(y,0);}
   for(int i=0;i<(int)req.size();i++){
    auto[y,c]=req[i];int p=c^init.par[y],comp=init.comp[y];
    for(auto q:pins[comp])if((q[2]^init.par[q[0]])!=p){M m=path(y,q[0]);put(m,index[q[1]]);W.push_back(m);}
    for(int j=0;j<i;j++){auto[z,d]=req[j];if(init.comp[z]==comp&&(d^init.par[z])!=p)W.push_back(path(y,z));}
   }
   sort(W.begin(),W.end(),[](auto&a,auto&b){return cnt(a)<cnt(b);});vector<M>clean;for(auto&m:W){bool ok=true;for(auto&n:clean)if(sub(n,m)){ok=false;break;}if(ok)clean.push_back(m);}
   unordered_set<M,MH>seen;
   auto rec=[&](auto&&self,M m)->void{
    if(!seen.insert(m).second)return;supportNodes++;int j=0;while(j<(int)clean.size()&&hit(clean[j],m))j++;
    if(j==(int)clean.size()){
      for(auto&u:supports)if(sub(u,m))return;
      auto fresh=dynamic(x,side,m);
      if(!fresh){supports.insert(m);return;}
      if(cnt(m)>=K)return;
      for(int v:ids(*fresh)){M z=m;put(z,v);self(self,z);}return;
    }
    if(cnt(m)>=K)return;
    for(int v:ids(clean[j])){M z=m;put(z,v);self(self,z);}
   };rec(rec,M{});
  }
  // Only minimal supports matter (if a smaller support already enables x).
  vector<M>L(supports.begin(),supports.end());sort(L.begin(),L.end(),[](auto&a,auto&b){return cnt(a)<cnt(b);});vector<M>min;
  for(auto&m:L){bool ok=true;for(auto&n:min)if(sub(n,m)){ok=false;break;}if(ok){min.push_back(m);I[m].push_back(x);}}
 }
 cout<<"support keys "<<I.size()<<" support nodes "<<supportNodes<<" dynamic builds "<<dynamicBuilds<<" preprocessing "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 long long cases=0,survive=0,nodes=0;vector<int>remove;array<int,N>stamp{};int tick=0;
 auto save=[&](State const&z){vector<int>W;for(int x:z.V){int c=z.pin[z.comp[x]];if(c<0)c=0;int b=c^z.par[x];W.push_back((x&((1<<coord)-1))|((x>>coord)<<(coord+1))|(b<<coord));}
  assert(W.size()>=199);for(int i=0;i<(int)W.size();i++)for(int j=0;j<i;j++)assert(!bad(W[i],W[j]));ofstream o("answer-recolor-witness-"+to_string(coord)+".txt");for(int a:W)for(int j=10;j>=-1;j--)if(j<0)o<<"\n";else o<<(a>>j&1);};
 vector<int>added;
 auto insertRec=[&](auto&&self,State const&z,RollbackColor&d,vector<int>const&R,int pos,int need)->bool{
  nodes++;if(!need){State q=z;for(int x:added)q.add(x);assert(build(q));save(q);return true;}
  for(int i=pos;i<(int)R.size();i++){if(int(R.size())-i<need)return false;int x=R[i],mark=d.checkpoint();
   if(d.insert(x)){added.push_back(x);if(self(self,z,d,R,i+1,need-1))return true;added.pop_back();}d.undo(x,mark);}
  return false;
 };
 auto test=[&]()->bool{
  cases++;tick++;vector<int>R;
  for(unsigned m=0;m<(1u<<K);m++){M U;for(int j=0;j<K;j++)if(m>>j&1)put(U,remove[j]);auto it=I.find(U);if(it!=I.end())for(int x:it->second)if(stamp[x]!=tick){stamp[x]=tick;R.push_back(x);}}
  if(int(R.size())<K+1)return false;survive++;State z=init;for(int i:remove)z.del(init.V[i]);assert(build(z));
  vector<int>V;for(int x:R)if(can(z,x))V.push_back(x);
  if(int(V.size())<K+1)return false;RollbackColor d(z);added.clear();return insertRec(insertRec,z,d,V,0,K+1);
 };
 // Enumerate only unions of candidate supports. Once a union enables K+1
 // distinct candidates, every size-K superset is tested. Extra removed vertices
 // that were not needed by the necessary witnesses are still allowed.
 vector<M>sup;vector<vector<int>const*>labels;for(auto&[m,L]:I){sup.push_back(m);labels.push_back(&L);}
 struct Item{M missing;int idx;};unordered_map<M,vector<Item>,MH>ix[3];
 for(int i=0;i<(int)sup.size();i++){auto V=ids(sup[i]);for(int u=0;u<(int)V.size();u++){
  M key=sup[i],d;flip(key,V[u]);put(d,V[u]);ix[1][key].push_back({d,i});
  for(int v=0;v<u;v++){M k=key,e=d;flip(k,V[v]);put(e,V[v]);ix[2][k].push_back({e,i});}
 }}
 vector<M>Q={M{}};unordered_set<M,MH>seen={M{}},tested;long long unionVisits=0;bool found=false,unknown=false;
 auto enabled=[&](M const&U){array<bool,N>en{};int n=0;auto V=ids(U);M m;unsigned prev=0;for(unsigned j=0;j<(1u<<V.size());j++){unsigned g=j^(j>>1);if(j)flip(m,V[__builtin_ctz(g^prev)]);prev=g;auto it=I.find(m);if(it!=I.end())for(int x:it->second)if(!en[x]){en[x]=true;n++;}}return make_pair(en,n);};
 for(size_t h=0;h<Q.size();h++){
  if(h>=size_t(cap)||Q.size()>size_t(cap)*2){unknown=true;break;}M U=Q[h];auto V=ids(U);int size=V.size(),r=K-size;auto[en,n]=enabled(U);
  if(n>=K+1){
   vector<int>other;for(int i=0;i<(int)init.V.size();i++)if(!((U.a[i/64]>>(i%64))&1))other.push_back(i);vector<int>extra;
   auto fill=[&](auto&&self,int p,int need)->bool{if(!need){M m=U;for(int v:extra)put(m,v);if(!tested.insert(m).second)return false;remove=ids(m);return test();}
    for(int i=p;i<=int(other.size())-need;i++){extra.push_back(other[i]);if(self(self,i+1,need-1))return true;extra.pop_back();}return false;};
   if(fill(fill,0,r)){found=true;break;}continue;
  }
  if(!r)continue;
  auto extend=[&](M const&d,int i){unionVisits++;bool add=false;for(int x:*labels[i])if(!en[x]){add=true;break;}if(!add)return;M z=uni(U,d);if(z==U)return;if(seen.insert(z).second)Q.push_back(z);};
  if(r<=2){M m;unsigned prev=0;for(unsigned j=0;j<(1u<<size);j++){unsigned g=j^(j>>1);if(j)flip(m,V[__builtin_ctz(g^prev)]);prev=g;
    for(int k=1;k<=r;k++){auto it=ix[k].find(m);if(it!=ix[k].end())for(auto&e:it->second)if(!hit(U,e.missing))extend(e.missing,e.idx);}
   }
  }else for(int i=0;i<(int)sup.size();i++)if(cnt(uni(U,sup[i]))<=K)extend(sup[i],i);
  if(h%100000==99999)cout<<"support unions "<<h+1<<" of "<<Q.size()<<" checked removals "<<tested.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<(found?"FOUND":unknown?"UNKNOWN":"EXACT")<<" support unions "<<Q.size()<<" union visits "<<unionVisits<<" threshold survivors "<<survive<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
