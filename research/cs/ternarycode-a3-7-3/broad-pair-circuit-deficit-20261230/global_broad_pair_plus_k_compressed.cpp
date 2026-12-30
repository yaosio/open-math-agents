// Exact (uncapped) four-outsider search in matching-slot union cases.
// Single outsider feasibility under <=3 omitted slots is monotone.
// Any current implication contradiction has a concrete directed path
// from a forced true to a forced false. To resolve it one MUST omit
// a matched node on that path or its chosen unmatched forcing source.
// Branch only on these witness slots, memoize sorted omission masks,
// collect all minimal feasible omission sets. Count exact-size
// supersets with >=4 individually possible outsiders, then use
// simultaneous implication closure and a compatibility 4-clique test.
// A timeout is unknown; found 100-word witness is directly verified.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;using B=bitset<N>;B K[N],all;
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
vector<int> bits(B x){vector<int>r;for(size_t i=x._Find_first();i<N;i=x._Find_next(i))r.push_back(i);return r;}
uint64_t enc(vector<int> v){sort(v.begin(),v.end());uint64_t z=0;for(int x:v)z=128*z+x+1;return z;}
vector<int> dec(uint64_t z){vector<int>v;while(z){v.push_back(z%128-1);z/=128;}reverse(v.begin(),v.end());return v;}
bool subset(const vector<int>&a,const vector<int>&b){return includes(b.begin(),b.end(),a.begin(),a.end());}
int main(int argc,char**argv){for(int i=0;i<N;i++){all.set(i);for(int j=0;j<i;j++)if(hd(i,j)<3)K[i].set(j),K[j].set(i);}
 ifstream pf(argv[1]);int np;pf>>np;vector<B>parents(np);for(auto&A:parents)for(int j=0;j<99;j++){int w;pf>>w;A.set(w);}
 int n;cin>>n;int limit=argc>2?atoi(argv[2]):n;int nout=argc>3?atoi(argv[3]):4;assert(nout>=3&&nout<=5);int target=100-nout;
 for(int h=0;h<n&&h<limit;h++){
  int a,b,cap,nu,ns,m,nq;cin>>a>>b>>cap>>nu>>ns>>m>>nq;B U,un,used,left,right;vector<int>single(ns);vector<pair<int,int>>M(m);int w;for(int i=0;i<nu;i++)cin>>w,U.set(w);for(int&i:single)cin>>i,un.set(i);
  for(auto&[x,y]:M){cin>>x>>y;assert(U[x]&&U[y]&&K[x][y]&&!used[x]&&!used[y]&&!un[x]&&!un[y]);used.set(x);used.set(y);left.set(x);right.set(y);}
  for(int i=0;i<nq;i++)cin>>w; // earlier k=3 list, not valid as full k=4 pool
  assert((used|un)==U&&ns+m==cap&&cap>=target&&cap<=99);
  for(int x:bits(left))assert((K[x]&left).none());for(int y:bits(right))assert((K[y]&right).none());for(int x:bits(un))assert((K[x]&un).none());
  vector<vector<int>>g(m);vector<vector<int>>trueS(m),falseS(m);
  for(int i=0;i<m;i++){
   for(int j=0;j<m;j++)if(i!=j&&K[M[i].first][M[j].second])g[i].push_back(j);
   for(int j=0;j<ns;j++){if(K[M[i].second][single[j]])trueS[i].push_back(j);if(K[M[i].first][single[j]])falseS[i].push_back(j);}
  }
  int k=cap-target;B Q=all&~(parents[a]|parents[b]);vector<B>loss;
  for(int x:single)loss.push_back(K[x]);for(auto [u,v]:M)loss.push_back(K[u]&K[v]);
  // Layered hard-loss filter, exactly <=k losses.
  vector<B>layer(k+1);layer[0]=Q;for(auto z:loss){for(int j=k;j>0;j--)layer[j]=(layer[j]&~z)|(layer[j-1]&z);layer[0]&=~z;}
  B eligible;for(auto q:layer)eligible|=q;
  vector<vector<vector<int>>>mins(N);vector<int>good;
  uint64_t choose[100][7]={};for(int i=0;i<=cap;i++){choose[i][0]=1;for(int j=1;j<=k;j++)choose[i][j]=(i?choose[i-1][j]+choose[i-1][j-1]:0);}
  auto rank=[&](vector<int>S){sort(S.begin(),S.end());uint64_t z=0;for(int i=0;i<k;i++)z+=choose[S[i]][i+1];return z;};
  assert(choose[cap][k]<10000000);vector<uint16_t>cnt(choose[cap][k]),stamp(choose[cap][k]);vector<uint64_t>touched;
  long long nodes=0,feasible=0,sets=0;bool capped=false;auto start=chrono::steady_clock::now();
  // Return a concrete unavoidable contradiction's slots, or empty if SAT.
  auto witness=[&](int w,const vector<int>&O){
   bool omit[100]={};for(int i:O)omit[i]=true;
   for(int i=0;i<ns;i++)if(!omit[i]&&K[w][single[i]])return vector<int>{i};
   vector<int>pred(m,-2),src(m,-1),fal(m,-2);queue<int>q;
   for(int i=0;i<m;i++)if(!omit[ns+i]){
    auto [x,y]=M[i];int ts=K[w][y]?-1:-2,fs=K[w][x]?-1:-2;
    if(ts==-2)for(int z:trueS[i])if(!omit[z]){ts=z;break;}
    if(fs==-2)for(int z:falseS[i])if(!omit[z]){fs=z;break;}
    if(ts!=-2)pred[i]=-1,src[i]=ts,q.push(i);
    fal[i]=fs;
   }
   while(!q.empty()){int i=q.front();q.pop();if(fal[i]!=-2){vector<int>z;int v=i;if(fal[i]>=0)z.push_back(fal[i]);
     while(v>=0){z.push_back(ns+v);if(pred[v]<0&&src[v]>=0)z.push_back(src[v]);v=pred[v];}sort(z.begin(),z.end());z.erase(unique(z.begin(),z.end()),z.end());return z;}
    for(int j:g[i])if(!omit[ns+j]&&pred[j]==-2)pred[j]=i,src[j]=src[i],q.push(j);
   }
   return vector<int>{};
  };
  for(int w:bits(eligible)){
   vector<int>O;for(int j=0;j<cap;j++)if(loss[j][w])O.push_back(j);assert(int(O.size())<=k);set<uint64_t>seen;vector<vector<int>>valid;
   auto rec=[&](auto&&self,vector<int>T)->void{
    nodes++;if((nodes&4095)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>55){capped=true;return;}
    if(capped)return;sort(T.begin(),T.end());if(!seen.insert(enc(T)).second)return;
    for(auto&r:valid)if(subset(r,T))return;
    auto E=witness(w,T);if(E.empty()){valid.push_back(T);return;}
    if(int(T.size())==k)return;
    for(int x:E){assert(!binary_search(T.begin(),T.end(),x));auto U=T;U.push_back(x);self(self,U);}
   };
   rec(rec,O);if(capped)break;
   for(auto&T:valid){bool nonmin=false;for(auto&U:valid)if(U!=T&&subset(U,T))nonmin=true;if(!nonmin)mins[w].push_back(T);}
   if(mins[w].empty())continue;good.push_back(w);feasible++;sets+=mins[w].size();
   // Each outsider contributes only once to each exact omission set.
   for(auto&T:mins[w]){
    auto extend=[&](auto&&self,vector<int>S,int lo)->void{if(int(S.size())==k){auto z=rank(S);assert(z<cnt.size());if(stamp[z]!=w+1){stamp[z]=w+1;if(!cnt[z])touched.push_back(enc(S));cnt[z]++;}return;}for(int x=lo;x<cap;x++)if(find(S.begin(),S.end(),x)==S.end()){auto U=S;U.push_back(x);self(self,U,x+1);}};
    extend(extend,T,0);
   }
   if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>55){capped=true;break;}
  }
  // Build a compact inverse omission-set -> individually feasible
  // outsider list, only for sets with enough candidates. Reuses the
  // same audited minimal-set superset enumeration, eliminating a
  // scan of every outsider/minimal family at every omission set.
  vector<uint32_t>offset(cnt.size(),UINT32_MAX),cursor;
  uint64_t total=0;
  for(uint64_t code:touched){auto id=rank(dec(code));if(cnt[id]>=nout){assert(total+cnt[id]<UINT32_MAX);offset[id]=total;total+=cnt[id];}}
  vector<uint16_t>byset(total);cursor=offset;fill(stamp.begin(),stamp.end(),0);
  if(!capped)for(int w:good){
   for(auto&T:mins[w]){
    auto extend=[&](auto&&self,vector<int>S,int lo)->void{if(int(S.size())==k){auto z=rank(S);if(offset[z]!=UINT32_MAX&&stamp[z]!=w+1){stamp[z]=w+1;assert(cursor[z]<offset[z]+cnt[z]);byset[cursor[z]++]=w;}return;}for(int x=lo;x<cap;x++)if(find(S.begin(),S.end(),x)==S.end()){auto U=S;U.push_back(x);self(self,U,x+1);}};
    extend(extend,T,0);
   }
   if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>65){capped=true;break;}
  }
  if(!capped)for(uint64_t code:touched){auto id=rank(dec(code));if(offset[id]!=UINT32_MAX)assert(cursor[id]==offset[id]+cnt[id]);}
  long long slotCandidates=0,edges=0;
  if(!capped)for(uint64_t code:touched){auto O=dec(code);auto rankid=rank(O);if(cnt[rankid]<nout)continue;
   slotCandidates++;if((slotCandidates&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>90){capped=true;break;}assert(int(O.size())==k);bool omit[100]={};for(int j:O)omit[j]=true;B Q;
   assert(offset[rankid]!=UINT32_MAX);for(uint32_t p=offset[rankid];p<offset[rankid]+cnt[rankid];p++)Q.set(byset[p]);
   assert(Q.count()==size_t(cnt[rankid]));
   // Most feasible omission sets have a tiny outsider pool. Compress
   // both triggers and compatibility graph to one native 64-bit word.
   // This is the same implication closure with only local indexing.
   if(Q.count()<=64){
    vector<int>V=bits(Q);int l=V.size();uint64_t full=l==64?~0ULL:(1ULL<<l)-1;B un0=un;for(int s:O)if(s<ns)un0.reset(single[s]);
    vector<uint64_t>T(m),F(m);vector<char>inq(m);queue<int>q;
    for(int i=0;i<m;i++)if(!omit[ns+i]){auto[x,y]=M[i];for(int a=0;a<l;a++){if(K[y][V[a]])T[i]|=1ULL<<a;if(K[x][V[a]])F[i]|=1ULL<<a;}if((K[y]&un0).any())T[i]=full;if((K[x]&un0).any())F[i]=full;if(T[i])q.push(i),inq[i]=1;}
    while(!q.empty()){int i=q.front();q.pop();inq[i]=0;for(int j:g[i])if(!omit[ns+j]){auto z=T[i]&~T[j];if(z){T[j]|=z;if(!inq[j])q.push(j),inq[j]=1;}}}
    for(int i=0;i<m;i++)if(!omit[ns+i])assert(!(T[i]&F[i]));
    vector<uint64_t>A(l);for(int a=0;a<l;a++){uint64_t Y=full&~(1ULL<<a);for(int b=0;b<l;b++)if(K[V[a]][V[b]])Y&=~(1ULL<<b);for(int j=0;j<m&&Y;j++)if(!omit[ns+j]){if(T[j]>>a&1)Y&=~F[j];if(F[j]>>a&1)Y&=~T[j];}A[a]=Y;edges+=__builtin_popcountll(Y);}
    vector<int>chosen;auto clique=[&](auto&&self,uint64_t P,int k)->bool{if(k==0)return true;while(__builtin_popcountll(P)>=k){int v=__builtin_ctzll(P);P&=P-1;chosen.push_back(v);if(self(self,P&A[v],k-1))return true;chosen.pop_back();}return false;};
    if(clique(clique,full,nout)){B S=un0;uint64_t c=0;for(int v:chosen)c|=1ULL<<v;for(int i=0;i<m;i++)if(!omit[ns+i])S.set((T[i]&c)?M[i].first:M[i].second);assert(S.count()==size_t(target));for(int v:chosen)S.set(V[v]);assert(S.count()==100);for(int w:bits(S))assert((K[w]&S).none());cout<<"ACTUAL100 VERIFIED case "<<h<<endl;ofstream f("/tmp/a373-near-pair-plus-k-ANSWER.txt");for(int w:bits(S))f<<w<<" ";f<<"\n";return 0;}
    continue;
   }
   B un0=un;for(int s:O)if(s<ns)un0.reset(single[s]);vector<B>T(m),F(m);vector<char>inq(m);queue<int>q;
   for(int i=0;i<m;i++)if(!omit[ns+i]){auto [x,y]=M[i];T[i]=K[y]&Q;F[i]=K[x]&Q;if((K[y]&un0).any())T[i]=Q;if((K[x]&un0).any())F[i]=Q;if(T[i].any())q.push(i),inq[i]=1;}
   while(!q.empty()){int i=q.front();q.pop();inq[i]=0;for(int j:g[i])if(!omit[ns+j]){B z=T[i]&~T[j];if(z.any()){T[j]|=z;if(!inq[j])q.push(j),inq[j]=1;}}}
   B bad;for(int i=0;i<m;i++)if(!omit[ns+i])bad|=T[i]&F[i];assert((bad&Q).none());
   vector<int>V=bits(Q);vector<B>A(V.size());int idx[N];for(int i=0;i<(int)V.size();i++)idx[V[i]]=i;
   for(int i=0;i<(int)V.size();i++){int x=V[i];B Y=Q&~K[x];Y.reset(x);for(int j=0;j<m&&Y.any();j++)if(!omit[ns+j]){if(T[j][x])Y&=~F[j];if(F[j][x])Y&=~T[j];}A[i]=Y;edges+=Y.count();}
   vector<int>S4;auto clique=[&](auto&&self,B P,int k)->bool{if(k==0)return true;while(P.count()>=size_t(k)){int v=P._Find_first();P.reset(v);S4.push_back(v);if(self(self,P&A[idx[v]],k-1))return true;S4.pop_back();}return false;};
   if(clique(clique,Q,nout)){B S=un0;for(int i=0;i<m;i++)if(!omit[ns+i]){bool tr=false;for(int w:S4)tr|=T[i][w];S.set(tr?M[i].first:M[i].second);}assert(S.count()==size_t(target));for(int w:S4)S.set(w);assert(S.count()==100);for(int w:bits(S))assert((K[w]&S).none());cout<<"ACTUAL100 VERIFIED case "<<h<<endl;ofstream f("/tmp/a373-near-pair-plus-k-ANSWER.txt");for(int w:bits(S))f<<w<<" ";f<<"\n";return 0;}
  }
  cout<<"case "<<h<<" cap "<<cap<<" eligible "<<eligible.count()<<" witness nodes "<<nodes<<" feasible individuals "<<feasible<<" min omissions "<<sets<<" exact slots with >=K "<<slotCandidates<<" directed edges "<<edges<<" capped "<<capped<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
}
