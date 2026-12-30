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
 auto ordered=axis;sort(ordered.begin(),ordered.end());array<int,7>p{0,1,2,3,4,5,6};Code best;best.fill(INT_MAX);array<array<int,3>,7>Q;
 do{bool ok=true;for(int j=0;j<7;j++)if(axis[p[j]]!=ordered[j])ok=false;if(!ok)continue;
  function<void(int)>visit=[&](int j){if(j==7){Code a;for(int i=0;i<99;i++){int w=V[i],z=0;for(int k=0;k<7;k++)z=3*z+Q[k][F[w][p[k]]];a[i]=z;}sort(a.begin(),a.end());best=min(best,a);transforms++;return;}for(auto q:map[p[j]]){Q[j]=q;visit(j+1);}};visit(0);
 }while(next_permutation(p.begin(),p.end()));return best;
}

// Explore exact graph of all known valid99 codes under single replacement.
// A zero-blocker outside word is an actual100. A one-blocker outside
// word gives a valid99 neighbor by replacing that unique blocker.
// Exact Hamming canonicalization prevents visiting equivalent codes.
int main(int argc,char**argv){
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)F[i][j]=z%3,z/=3;}
 vector<vector<int>>K(2187);static bool bad[2187][2187];
 auto hd=[](int x,int y){int d=0;for(int k=0;k<7;k++)d+=F[x][k]!=F[y][k];return d;};
 for(int i=0;i<2187;i++)for(int j=0;j<i;j++)if(hd(i,j)<3){K[i].push_back(j);K[j].push_back(i);bad[i][j]=bad[j][i]=true;}
 auto canon=[&](const Code&S){memset(N,0,sizeof N);V.assign(S.begin(),S.end());for(int w:V)for(int i=0;i<7;i++)for(int j=0;j<7;j++)N[3*i+F[w][i]][3*j+F[w][j]]++;return canonical();};
 int n,limit=atoi(argv[1]),secs=atoi(argv[2]);cin>>n;map<Code,int>seen;vector<Code>Q;Q.reserve(limit+100);
 for(int k=0;k<n;k++){Code S;for(int&w:S)cin>>w;sort(S.begin(),S.end());assert(unique(S.begin(),S.end())==S.end());for(int i=0;i<99;i++)for(int j=0;j<i;j++)assert(!bad[S[i]][S[j]]);Code C=canon(S);if(seen.emplace(C,Q.size()).second)Q.push_back(C);}
 int base=Q.size();long long edges=0;map<int,long long>hist;auto start=chrono::steady_clock::now();int done=0;bool cap=false;
 for(;done<(int)Q.size();done++){
  if((int)Q.size()>=limit||chrono::duration<double>(chrono::steady_clock::now()-start).count()>secs){cap=true;break;}
  Code S=Q[done];bool in[2187]={};int c[2187]={},block[2187]={};for(int w:S){in[w]=true;for(int v:K[w])c[v]++,block[v]=w;}
  int deg=0;
  for(int v=0;v<2187;v++)if(!in[v]){
   if(c[v]==0){vector<int>A(S.begin(),S.end());A.push_back(v);assert(A.size()==100);for(int x:A)for(int y:A)if(x!=y)assert(!bad[x][y]);
    ofstream f("/tmp/a373-valid99-switch-ANSWER.txt");for(int x:A){for(int k=0;k<7;k++)f<<F[x][k];f<<'\n';}cout<<"ACTUAL100 VERIFIED at class "<<done<<" total discovered "<<Q.size()<<endl;return 0;}
   if(c[v]==1){deg++;edges++;Code T=S;auto p=find(T.begin(),T.end(),block[v]);assert(p!=T.end());*p=v;assert(!in[v]);Code R=canon(T);if(seen.emplace(R,Q.size()).second)Q.push_back(R);}
  }
  hist[deg]++;if(done%1000==999)cout<<"visited "<<done+1<<" discovered "<<Q.size()<<" edges "<<edges<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<(cap?"CAP":"COMPONENTS EXHAUSTED")<<" base "<<base<<" visited "<<done<<" discovered "<<Q.size()<<" directed swap edges "<<edges<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" degree histogram";for(auto [d,h]:hist)cout<<" "<<d<<":"<<h;cout<<endl;
 ofstream f(argv[3]);int m=min(500,(int)Q.size()-base);f<<m<<'\n';for(int i=0;i<m;i++){auto&S=Q[base+i];for(int w:S)f<<w<<" ";f<<'\n';}
}
