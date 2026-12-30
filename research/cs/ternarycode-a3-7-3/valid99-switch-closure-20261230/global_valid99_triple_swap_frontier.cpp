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
// Irreducible 3-trades beyond <=2-swap closed components. Each added
// outsider blocks >=2 old words; every pair blocker-union has size3;
// common removed triple U. If an individual blocks <=1, or pair
// blocks <=2, pad deletions within U and execute proper 1/2 exchange
// first, so target already in <=2-swap closure. Group size2 and size3
// masks by common triple; pair of identical size2 type is reducible.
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
 vector<Code>newseeds;long long trades=0,hits=0,old=0,cells=0;bool cap=false;int visit=argc>5?atoi(argv[5]):0,limit=atoi(argv[3]),secs=atoi(argv[4]);auto start=chrono::steady_clock::now();
 for(;visit<(int)n;visit++){
  if((int)newseeds.size()>=limit||chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs){cap=true;break;}
  Code S=Q[visit];setN(S);bool in[2187]={};int c[2187]={},block[2187][3]={};
  for(int w:S){in[w]=true;for(int x:K[w]){if(c[x]<3)block[x][c[x]]=w;c[x]++;}}
  map<array<int,2>,vector<int>>G2;map<array<int,3>,vector<int>>G3;set<array<int,3>>T;
  for(int x=0;x<2187;x++)if(!in[x]){
   assert(c[x]>0);
   if(c[x]==2){array<int,2>q{block[x][0],block[x][1]};sort(q.begin(),q.end());G2[q].push_back(x);}
   if(c[x]==3){array<int,3>q{block[x][0],block[x][1],block[x][2]};sort(q.begin(),q.end());G3[q].push_back(x);T.insert(q);}
  }
  vector<array<int,2>>V2;for(auto&[a,x]:G2)V2.push_back(a);
  for(int i=0;i<(int)V2.size();i++)for(int j=i+1;j<(int)V2.size();j++){set<int>u{V2[i][0],V2[i][1],V2[j][0],V2[j][1]};if(u.size()==3){array<int,3>q;copy(u.begin(),u.end(),q.begin());T.insert(q);}}
  for(auto U:T){vector<pair<int,int>>Z;auto it=G3.find(U);if(it!=G3.end())for(int x:it->second)Z.emplace_back(x,3);
   for(int k=0;k<3;k++){array<int,2>a;int j=0;for(int l=0;l<3;l++)if(l!=k)a[j++]=U[l];auto it=G2.find(a);if(it!=G2.end())for(int x:it->second)Z.emplace_back(x,k);}
   if(Z.size()<3)continue;cells++;
   for(int i=0;i<(int)Z.size();i++)for(int j=i+1;j<(int)Z.size();j++){
    auto [x,a]=Z[i];auto [y,b]=Z[j];if(bad[x][y]||(a==b&&a!=3))continue;
    for(int k=j+1;k<(int)Z.size();k++){auto [z,c]=Z[k];if(bad[x][z]||bad[y][z]||(c==a&&c!=3)||(c==b&&c!=3))continue;
     trades++;Code Q1=S;*find(Q1.begin(),Q1.end(),U[0])=x;*find(Q1.begin(),Q1.end(),U[1])=y;*find(Q1.begin(),Q1.end(),U[2])=z;sort(Q1.begin(),Q1.end());if(!raw.insert(Q1).second){hits++;continue;}
     for(int w:U)countword(w,-1);for(int w:{x,y,z})countword(w,1);V.assign(Q1.begin(),Q1.end());Code R=canonical();for(int w:{x,y,z})countword(w,-1);for(int w:U)countword(w,1);raw.insert(R);
     if(seen.insert(R).second)newseeds.push_back(R);else old++;
    }
   }
  }
  if(visit%500==499)cout<<"visited "<<visit+1<<" cells "<<cells<<" irreducible triples "<<trades<<" new "<<newseeds.size()<<" old "<<old<<" raw hits "<<hits<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<(cap?"CAP":"ALL IRREDUCIBLE TRIPLE SWAPS ENUMERATED")<<" visited "<<visit<<" cells "<<cells<<" trades "<<trades<<" new "<<newseeds.size()<<" old "<<old<<" raw hits "<<hits<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 ofstream o(argv[2],ios::binary);uint32_t nn=Q.size()+newseeds.size();o.write((char*)&nn,4);o.write((char*)&done,4);o.write((char*)&base,4);o.write((char*)&oldedge,8);o.write((char*)&m,4);for(auto [k,v]:hist){o.write((char*)&k,4);o.write((char*)&v,8);}for(auto&S:Q)for(int w:S){uint16_t q=w;o.write((char*)&q,2);}for(auto&S:newseeds)for(int w:S){uint16_t q=w;o.write((char*)&q,2);}
}
