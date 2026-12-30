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
// Independently recanonicalize the complete checkpoint using a DIFFERENT
// canonical ordering (minimum sequence of sorted prefix multisets).
// Verify every actual99, every swap neighbor, no zero-blocker extension,
// and reconstruct connected components via DSU. Equality keys need not
// match original canonical representatives; class counts and closure do.
struct H{size_t operator()(Code const&a)const noexcept{uint64_t h=0x9e3779b97f4a7c15ULL;for(int x:a)h=(h^uint64_t(x+1))*0xbf58476d1ce4e5b9ULL;return h^(h>>31);}};
int main(int argc,char**argv){
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)F[i][j]=z%3,z/=3;}
 vector<vector<int>>K(2187);static bool bad[2187][2187];auto hd=[](int x,int y){int d=0;for(int k=0;k<7;k++)d+=F[x][k]!=F[y][k];return d;};
 for(int i=0;i<2187;i++)for(int j=0;j<i;j++)if(hd(i,j)<3){K[i].push_back(j);K[j].push_back(i);bad[i][j]=bad[j][i]=true;}
 auto countword=[&](int w,int s){for(int i=0;i<7;i++)for(int j=0;j<7;j++)N[3*i+F[w][i]][3*j+F[w][j]]+=s;};
 auto setN=[&](const Code&S){memset(N,0,sizeof N);for(int w:S)countword(w,1);};
 auto canon=[&](const Code&S){setN(S);V.assign(S.begin(),S.end());return canonical();};
 ifstream f(argv[1],ios::binary);uint32_t n,done,base,m;long long oldedge;f.read((char*)&n,4);f.read((char*)&done,4);f.read((char*)&base,4);f.read((char*)&oldedge,8);f.read((char*)&m,4);assert(n==done&&base<=n);
 map<int,long long>oldhist;for(uint32_t i=0;i<m;i++){uint32_t k;long long v;f.read((char*)&k,4);f.read((char*)&v,8);oldhist[k]=v;}
 vector<Code>Q;unordered_map<Code,int,H>seen,raw;
 for(uint32_t j=0;j<n;j++){Code S;for(int&w:S){uint16_t q;f.read((char*)&q,2);w=q;}assert(is_sorted(S.begin(),S.end())&&unique(S.begin(),S.end())==S.end()&&S.back()<2187);for(int i=0;i<99;i++)for(int j=0;j<i;j++)assert(!bad[S[i]][S[j]]);Code C=canon(S);assert(seen.emplace(C,j).second);raw.emplace(S,j);raw.emplace(C,j);Q.push_back(C);}assert(f);
 vector<int>par(n),sz(n,1);iota(par.begin(),par.end(),0);auto root=[&](auto&&self,int x)->int{return par[x]==x?x:par[x]=self(self,par[x]);};
 auto join=[&](int a,int b){a=root(root,a);b=root(root,b);if(a==b)return;if(sz[a]<sz[b])swap(a,b);par[b]=a;sz[a]+=sz[b];};
 long long edges=0,hits=0,calls=0;map<int,long long>hist;auto start=chrono::steady_clock::now();
 for(uint32_t j=0;j<n;j++){Code S=Q[j];setN(S);bool in[2187]={};int c[2187]={},block[2187]={};for(int w:S){in[w]=true;for(int v:K[w])c[v]++,block[v]=w;}int deg=0;
  for(int v=0;v<2187;v++)if(!in[v]){assert(c[v]>0);if(c[v]==1){deg++;edges++;Code T=S;auto p=find(T.begin(),T.end(),block[v]);assert(p!=T.end());*p=v;sort(T.begin(),T.end());auto it=raw.find(T);int id;
   if(it!=raw.end())id=it->second,hits++;else{countword(block[v],-1);countword(v,1);V.assign(T.begin(),T.end());Code R=canonical();calls++;countword(v,-1);countword(block[v],1);auto it=seen.find(R);assert(it!=seen.end());id=it->second;raw.emplace(T,id);}join(j,id);}}
  hist[deg]++;if(j%500==499)cout<<"component replay "<<j+1<<" edges "<<edges<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 assert(edges==oldedge&&hist==oldhist);map<int,vector<int>>groups;for(int i=0;i<(int)n;i++)groups[root(root,i)].push_back(i);
 map<int,int>sizes;for(auto&[r,q]:groups)sizes[q.size()]++;
 cout<<"INDEPENDENT CLOSURE VERIFIED "<<n<<" classes "<<edges<<" directed edges "<<groups.size()<<" components raw hits "<<hits<<" canonical calls "<<calls<<" sizes";for(auto [k,v]:sizes)cout<<" "<<k<<":"<<v;cout<<endl;
 ofstream o(argv[2]);o<<groups.size()<<'\n';for(auto&[r,q]:groups){o<<q.size()<<" ";for(int j:q)o<<j<<" ";o<<'\n';}
}
