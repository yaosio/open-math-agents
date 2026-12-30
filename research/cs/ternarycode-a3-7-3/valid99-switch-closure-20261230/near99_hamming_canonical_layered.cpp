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
int main(){for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)F[i][j]=z%3,z/=3;}int n;cin>>n;map<Code,int>keys;V.resize(99);for(int k=0;k<n;k++){memset(N,0,sizeof N);set<int>S;for(int&w:V){cin>>w;assert(w>=0&&w<2187);S.insert(w);for(int i=0;i<7;i++)for(int j=0;j<7;j++)N[3*i+F[w][i]][3*j+F[w][j]]++;}assert(S.size()==99);Code q=canonical();auto[it,newkey]=keys.try_emplace(q,k);cout<<k<<" canonical representative "<<it->second<<"\n";}cout<<"END exact classes "<<keys.size()<<" transforms "<<transforms<<endl;}
