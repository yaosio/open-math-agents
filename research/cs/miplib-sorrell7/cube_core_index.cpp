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
using BM=array<uint16_t,16>;
struct Candidate{int w;Mask core;BM block{};int single;};
struct Block{int r;vector<int>W;vector<uint8_t>loss;vector<uint16_t>keep;};
int main(int ac,char**av){int K=atoi(av[1]);long long cap=atoll(av[2]),nodecap=atoll(av[3]);ifstream f("cube-data.txt");int M,T;f>>M>>T;vector<int>F(M);vector<bool>in(2048);for(int&w:F){f>>w;in[w]=true;}vector<Block>B(T);
 for(auto&b:B){f>>b.r;b.W.resize(2*b.r);for(int&w:b.W){f>>w;in[w]=true;}int q=1<<(2*b.r);b.loss.resize(q);b.keep.resize(q);
  // Small bipartite block; exact maximum independent via subset propagation:
  // best independent within available mask choose any available left subset,
  // then all right endpoints not adjacent to it.
  vector<int>adj(b.r);for(int i=0;i<b.r;i++)for(int j=0;j<b.r;j++)if(bad(b.W[i],b.W[b.r+j]))adj[i]|=1<<j;
  for(int del=0;del<q;del++){int left=((1<<b.r)-1)&~del,right=((1<<b.r)-1)&~(del>>b.r);int best=-1,keeper=0;
   for(int s=left;;s=(s-1)&left){int r=right;for(int i=0;i<b.r;i++)if(s>>i&1)r&=~adj[i];int z=__builtin_popcount((unsigned)s)+__builtin_popcount((unsigned)r);if(z>best){best=z;keeper=s|(r<<b.r);}if(!s)break;}
   assert(best<=b.r);b.loss[del]=b.r-best;b.keep[del]=keeper;
  }
 }
 vector<Candidate>C;unordered_map<Mask,vector<int>,H>I;
 for(int w=0;w<2048;w++)if(!in[w]){Candidate c;c.w=w;for(int i=0;i<M;i++)if(bad(w,F[i]))setbit(c.core,i);c.single=cnt(c.core);for(int j=0;j<T;j++){for(int i=0;i<2*B[j].r;i++)if(bad(w,B[j].W[i]))c.block[j]|=1<<i;c.single+=B[j].loss[c.block[j]];}if(c.single<K){I[c.core].push_back(C.size());C.push_back(c);}}
 cout<<"K "<<K<<" candidates "<<C.size()<<" core patterns "<<I.size()<<endl;
 vector<vector<uint8_t>>A(C.size(),vector<uint8_t>(C.size()));for(int i=0;i<(int)C.size();i++)for(int j=0;j<i;j++)A[i][j]=A[j][i]=!bad(C[i].w,C[j].w);
 unordered_set<Mask,H>S;vector<Mask>sup;
 for(int i=0;i<(int)C.size();i++)for(int j=0;j<i;j++)if(A[i][j]&&intersect(C[i].core,C[j].core)){Mask u=uni(C[i].core,C[j].core);if(cnt(u)<K&&S.insert(u).second)sup.push_back(u);}
 cout<<"support masks "<<sup.size()<<endl;
 // Index a support mask by the part retained in U and the one or two new bits.
 // For near-budget U this avoids scanning all support masks.
 unordered_map<Mask,vector<Mask>,H> ix[3];
 for(auto&s:sup){auto v=ids(s);for(int i=0;i<(int)v.size();i++){
   Mask key=s,d;flip(key,v[i]);setbit(d,v[i]);ix[1][key].push_back(d);
   for(int j=0;j<i;j++){Mask k=key,e=d;flip(k,v[j]);setbit(e,v[j]);ix[2][k].push_back(e);}
 }}
 for(int j=1;j<=2;j++)for(auto&[k,V]:ix[j]){sort(V.begin(),V.end(),[](auto&a,auto&b){return a.a<b.a;});V.erase(unique(V.begin(),V.end()),V.end());}

 // Enumerate all unions of core support masks; components may connect via
 // switch blocks, so disjoint unions cannot be excluded.
 vector<Mask>Q={Mask{}};unordered_set<Mask,H>seen;seen.insert(Mask{});long long cn=0,cl=0;auto t=chrono::steady_clock::now();vector<int>cur;
 auto save=[&](Mask const&u,BM const&b){vector<int>Z;for(int j=0;j<M;j++)if(!((u.a[j/64]>>(j%64))&1))Z.push_back(F[j]);for(int j=0;j<T;j++){auto z=B[j].keep[b[j]];for(int i=0;i<2*B[j].r;i++)if(z>>i&1)Z.push_back(B[j].W[i]);}for(int p:cur)Z.push_back(C[p].w);
  assert(Z.size()>=199);for(int i=0;i<(int)Z.size();i++)for(int j=0;j<i;j++)assert(!bad(Z[i],Z[j]));ofstream o("answer-cube-core.txt");for(int w:Z){for(int j=10;j>=0;j--)o<<(w>>j&1);o<<"\n";}};
 for(size_t h=0;h<Q.size();h++){if(h>=size_t(cap)||Q.size()>size_t(cap)*3||cn>=nodecap){cout<<"UNKNOWN cap masks "<<h<<" total "<<Q.size()<<" nodes "<<cn<<endl;return 0;}Mask U=Q[h];int sz=cnt(U);vector<int>W;auto a=ids(U);Mask z;unsigned prev=0;
  for(unsigned j=0;j<(1u<<sz);j++){unsigned g=j^(j>>1);if(j)flip(z,a[__builtin_ctz(g^prev)]);prev=g;auto it=I.find(z);if(it!=I.end())W.insert(W.end(),it->second.begin(),it->second.end());}
  if((int)W.size()>sz){
   cl++;sort(W.begin(),W.end(),[&](int i,int j){return C[i].single>C[j].single;});
   auto dfs=[&](auto&&self,vector<int>rem,Mask core,Mask twice,BM blocks)->bool{
    if(++cn>nodecap)return false;int cost=sz;for(int j=0;j<T;j++)cost+=B[j].loss[blocks[j]];
    if(cost>=K||cur.size()+rem.size()<=size_t(cost))return false;
    if(twice==U&&cur.size()>size_t(cost)){save(U,blocks);return true;}
    if(cur.size()>=size_t(K))return false;
    // Choose the unsatisfied twice-covered core vertex with the fewest available witnesses.
    int pivot=-1,need=0,mincount=INT_MAX;vector<int> hit;
    for(int v:a)if(!((twice.a[v/64]>>(v%64))&1)){
     int req=2-((core.a[v/64]>>(v%64))&1);vector<int> L;
     for(int w:rem)if((C[w].core.a[v/64]>>(v%64))&1)L.push_back(w);
     if(int(L.size())<req||cur.size()+req>size_t(K))return false;
     if(int(L.size())<mincount){pivot=v;need=req;mincount=L.size();hit=move(L);}
    }
    if(pivot>=0){
     // The first required witness in the fixed ordering. Only those earlier
     // pivot-hitting candidates are excluded; all other candidates remain.
     vector<int>R=rem;
     for(int w:hit){R.erase(find(R.begin(),R.end(),w));
      cur.push_back(w);BM b=blocks;for(int j=0;j<T;j++)b[j]|=C[w].block[j];
      vector<int>V;for(int v:R)if(A[w][v])V.push_back(v);
      if(self(self,V,uni(core,C[w].core),uni(twice,inter(core,C[w].core)),b))return true;cur.pop_back();
     }
     return false;
    }
    while(!rem.empty()){if(cur.size()+rem.size()<=size_t(cost)||cn>nodecap)return false;int w=rem.back();rem.pop_back();cur.push_back(w);BM b=blocks;for(int j=0;j<T;j++)b[j]|=C[w].block[j];vector<int>V;for(int v:rem)if(A[w][v])V.push_back(v);if(self(self,V,uni(core,C[w].core),uni(twice,inter(core,C[w].core)),b))return true;cur.pop_back();}
    return false;
   };
   if(dfs(dfs,W,Mask{},Mask{},BM{})){cout<<"FOUND core deletions "<<sz<<" outside "<<cur.size()<<" masks "<<h+1<<" nodes "<<cn<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
  }
  if(sz<K-1){
   int r=K-1-sz;
   if(r<=2){Mask key;unsigned p=0;
    for(unsigned j=0;j<(1u<<sz);j++){unsigned g=j^(j>>1);if(j)flip(key,a[__builtin_ctz(g^p)]);p=g;
     for(int m=1;m<=r;m++){auto it=ix[m].find(key);if(it!=ix[m].end())for(auto&d:it->second)if(!intersect(U,d)){Mask v=uni(U,d);if(seen.insert(v).second)Q.push_back(v);}}
    }
   }else for(auto&s:sup){Mask v=uni(U,s);if(cnt(v)<K&&seen.insert(v).second)Q.push_back(v);}
  }
  if(h%10000==9999)cout<<"masks "<<h+1<<" total "<<Q.size()<<" nodes "<<cn<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<(cn>=nodecap?"UNKNOWN":"EXACT")<<" masks "<<Q.size()<<" cliques "<<cl<<" nodes "<<cn<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
