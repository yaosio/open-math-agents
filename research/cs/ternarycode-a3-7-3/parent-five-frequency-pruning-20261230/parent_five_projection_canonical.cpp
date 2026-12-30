// Exact Hamming-isometry canonicalization of fixed projected100 sets.
// Refine 15 symbol-vertex labels by single counts and pair-marginal joint
// counts, retaining the axis blocks. Any Hamming isometry preserves all
// canonical labels. Sort axes by their sorted symbol-label triples and
// symbols by label. Exhaust ONLY tied-axis and tied-symbol permutations.
// Canonical-mask equality iff isometric. Scope: fixed projection feasibility,
// NOT bounded edits from differing parent labels.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,4>;
int F[243][5],W[2187][7];int N[15][15];vector<int>V;long long transforms=0;
struct Hash{size_t operator()(const M&m) const{U x=0xcbf29ce484222325ULL;for(U y:m)x=(x^y)*0x100000001b3ULL;return x;}};
struct Sig{array<int,28>a{};bool operator<(const Sig&o)const{return a<o.a;}bool operator==(const Sig&o)const{return a==o.a;}};
void refine(array<int,15>&lab){
 for(int i=0;i<15;i++)lab[i]=N[i][i];
 while(true){array<Sig,15>S;for(int i=0;i<15;i++){
   int b=i/3,z=0;S[i].a[z++]=lab[i];array<int,3>own{lab[3*b],lab[3*b+1],lab[3*b+2]};sort(own.begin(),own.end());for(int x:own)S[i].a[z++]=x;
   vector<array<int,6>>O;for(int c=0;c<5;c++)if(c!=b){array<pair<int,int>,3>q;for(int a=0;a<3;a++)q[a]={lab[3*c+a],N[i][3*c+a]};sort(q.begin(),q.end());array<int,6>r;int n=0;for(auto[a,b]:q){r[n++]=a;r[n++]=b;}O.push_back(r);}sort(O.begin(),O.end());for(auto r:O)for(int x:r)S[i].a[z++]=x;assert(z==28);
  }
  array<int,15>I; iota(I.begin(),I.end(),0);sort(I.begin(),I.end(),[&](int a,int b){return S[a]<S[b];});
  array<int,15>L;int c=0;for(int i=0;i<15;i++){if(i&&!(S[I[i]]==S[I[i-1]]))c++;L[I[i]]=c;}
  set<int>old(lab.begin(),lab.end());lab=L;if(c+1==(int)old.size())return;
 }
}
M canonical(){
 array<int,15>lab;refine(lab);array<array<int,3>,5>axis;vector<array<int,3>>map[5];
 for(int j=0;j<5;j++){
  axis[j]={lab[3*j],lab[3*j+1],lab[3*j+2]};sort(axis[j].begin(),axis[j].end());array<int,3>p{0,1,2};
  do{bool ok=true;for(int a=0;a<3;a++)if(lab[3*j+p[a]]!=axis[j][a])ok=false;if(ok){array<int,3>m;for(int a=0;a<3;a++)m[p[a]]=a;map[j].push_back(m);}}while(next_permutation(p.begin(),p.end()));
  assert(!map[j].empty());
 }
 auto ordered=axis;sort(ordered.begin(),ordered.end());array<int,5>p{0,1,2,3,4};M best;best.fill(~0ULL);
 do{bool yes=true;for(int j=0;j<5;j++)if(axis[p[j]]!=ordered[j])yes=false;if(!yes)continue;
  for(auto a:map[p[0]])for(auto b:map[p[1]])for(auto c:map[p[2]])for(auto d:map[p[3]])for(auto e:map[p[4]]){
   M q{};for(int w:V){int x=81*a[F[w][p[0]]]+27*b[F[w][p[1]]]+9*c[F[w][p[2]]]+3*d[F[w][p[3]]]+e[F[w][p[4]]];q[x/64]|=U(1)<<(x%64);}
   best=min(best,q);transforms++;
  }
 }while(next_permutation(p.begin(),p.end()));return best;
}
void add(int w,int d){for(int i=0;i<5;i++)for(int j=0;j<5;j++)N[3*i+F[w][i]][3*j+F[w][j]]+=d;}
int main(){
 for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;}
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3,z/=3;}
 int n,m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Z(c);for(auto&a:Z)for(auto&x:a)cin>>x;sort(Z.begin(),Z.end());
 unordered_map<M,array<int,3>,Hash>H;int op=-1,ot=-1;long long tests=0;auto start=chrono::steady_clock::now();
 for(auto[p,t,x]:Z){if(p!=op||t!=ot){V.clear();memset(N,0,sizeof N);for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];V.push_back(v);add(v,1);}op=p;ot=t;}
  V.push_back(x);add(x,1);M key=canonical();add(x,-1);V.pop_back();H.emplace(key,array<int,3>{p,t,x});
  tests++;if(tests%10000==0)cout<<"tested "<<tests<<" exact classes "<<H.size()<<" transforms "<<transforms<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 ofstream out("/tmp/a373-parent-five-orbit-reps.txt");for(auto&[key,z]:H)out<<z[0]<<" "<<z[1]<<" "<<z[2]<<"\n";
 cout<<"END tested "<<tests<<" exact classes "<<H.size()<<" transforms "<<transforms<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
