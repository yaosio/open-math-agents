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
// Append all independently checked valid99 source-corpus classes not
// already in the fully exhausted layered checkpoint. The old done index
// stays fixed, since all prior single-swap neighbors were exhausted.
int main(int argc,char**argv){
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)F[i][j]=z%3,z/=3;}
 auto canon=[&](const Code&S){memset(N,0,sizeof N);V.assign(S.begin(),S.end());for(int w:S)for(int i=0;i<7;i++)for(int j=0;j<7;j++)N[3*i+F[w][i]][3*j+F[w][j]]++;return canonical();};
 ifstream f(argv[1],ios::binary);uint32_t n,d,b,m;long long edge;f.read((char*)&n,4);f.read((char*)&d,4);f.read((char*)&b,4);f.read((char*)&edge,8);f.read((char*)&m,4);assert(n==d);
 vector<pair<uint32_t,long long>>hist;for(uint32_t i=0;i<m;i++){uint32_t k;long long v;f.read((char*)&k,4);f.read((char*)&v,8);hist.emplace_back(k,v);}
 set<Code>seen;vector<Code>Q;
 for(uint32_t j=0;j<n;j++){Code S;for(int&w:S){uint16_t q;f.read((char*)&q,2);w=q;}assert(seen.insert(S).second);Q.push_back(S);}assert(f);
 int num;cin>>num;long long existing=0;for(int j=0;j<num;j++){Code S;for(int&w:S)cin>>w;sort(S.begin(),S.end());assert(unique(S.begin(),S.end())==S.end());for(int i=0;i<99;i++)for(int j=0;j<i;j++){int z=0;for(int k=0;k<7;k++)z+=F[S[i]][k]!=F[S[j]][k];assert(z>=3);}
  Code C=canon(S);if(seen.insert(C).second)Q.push_back(C);else existing++;
 }
 cout<<"source valid99 "<<num<<" old closed "<<n<<" new classes "<<Q.size()-n<<" existing/duplicate "<<existing<<endl;
 ofstream o(argv[2],ios::binary);uint32_t nn=Q.size();o.write((char*)&nn,4);o.write((char*)&d,4);o.write((char*)&b,4);o.write((char*)&edge,8);o.write((char*)&m,4);for(auto[k,v]:hist){o.write((char*)&k,4);o.write((char*)&v,8);}for(auto&S:Q)for(int w:S){uint16_t z=w;o.write((char*)&z,2);}
}
