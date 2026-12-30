// Exact 4D Hamming orbit reduction of all through-added-point slices.
// Refine 12 symbol vertices via single and pair marginal counts, sort axes
// and symbols by invariant labels, exhaust only tied permutations. Same
// canonical bitmask iff Hamming-isometric. Frequency prioritization is
// independent of hidden colors and ideal for unrestricted slice SAT tests.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using V64=uint64_t;
int F[243][5],W[2187][7],D[81][4],drop[5][243],N[12][12];vector<int>V;
struct Hash{size_t operator()(U x)const{return (V64)x*0x9e3779b97f4a7c15ULL+((V64)(x>>64))*0x94d049bb133111ebULL;}};
struct Sig{array<int,22>a{};bool operator<(const Sig&o)const{return a<o.a;}bool operator==(const Sig&o)const{return a==o.a;}};
long long transformations=0;
void refine(array<int,12>&lab){for(int i=0;i<12;i++)lab[i]=N[i][i];while(true){array<Sig,12>S;for(int i=0;i<12;i++){
  int b=i/3,z=0;S[i].a[z++]=lab[i];array<int,3>own{lab[3*b],lab[3*b+1],lab[3*b+2]};sort(own.begin(),own.end());for(int x:own)S[i].a[z++]=x;vector<array<int,6>>O;
  for(int c=0;c<4;c++)if(c!=b){array<pair<int,int>,3>q;for(int a=0;a<3;a++)q[a]={lab[3*c+a],N[i][3*c+a]};sort(q.begin(),q.end());array<int,6>r;int k=0;for(auto[a,b]:q){r[k++]=a;r[k++]=b;}O.push_back(r);}sort(O.begin(),O.end());for(auto r:O)for(int x:r)S[i].a[z++]=x;assert(z==22);}
  array<int,12>I;iota(I.begin(),I.end(),0);sort(I.begin(),I.end(),[&](int a,int b){return S[a]<S[b];});array<int,12>L;int c=0;for(int i=0;i<12;i++){if(i&&!(S[I[i]]==S[I[i-1]]))c++;L[I[i]]=c;}set<int>old(lab.begin(),lab.end());lab=L;if(c+1==(int)old.size())return;}}
U canonical(U mask){V.clear();memset(N,0,sizeof N);for(int x=0;x<81;x++)if(mask>>x&1){V.push_back(x);for(int i=0;i<4;i++)for(int j=0;j<4;j++)N[3*i+D[x][i]][3*j+D[x][j]]++;}
 array<int,12>L;refine(L);array<array<int,3>,4>axis;vector<array<int,3>>map[4];
 for(int j=0;j<4;j++){axis[j]={L[3*j],L[3*j+1],L[3*j+2]};sort(axis[j].begin(),axis[j].end());array<int,3>p{0,1,2};do{bool ok=true;for(int a=0;a<3;a++)if(L[3*j+p[a]]!=axis[j][a])ok=false;if(ok){array<int,3>m;for(int a=0;a<3;a++)m[p[a]]=a;map[j].push_back(m);}}while(next_permutation(p.begin(),p.end()));assert(!map[j].empty());}
 auto ordered=axis;sort(ordered.begin(),ordered.end());array<int,4>p{0,1,2,3};U best=~U(0);
 do{bool yes=true;for(int j=0;j<4;j++)if(axis[p[j]]!=ordered[j])yes=false;if(!yes)continue;for(auto a:map[p[0]])for(auto b:map[p[1]])for(auto c:map[p[2]])for(auto d:map[p[3]]){
  U q=0;for(int w:V){int x=27*a[D[w][p[0]]]+9*b[D[w][p[1]]]+3*c[D[w][p[2]]]+d[D[w][p[3]]];q|=U(1)<<x;}best=min(best,q);transformations++;
 }}while(next_permutation(p.begin(),p.end()));return best;
}
int main(){
 for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;for(int j=0;j<5;j++){int x=0;for(int k=0;k<5;k++)if(k!=j)x=3*x+F[i][k];drop[j][i]=x;}}
 for(int i=0;i<81;i++){int z=i;for(int j=3;j>=0;j--)D[i][j]=z%3,z/=3;}for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3,z/=3;}
 int n,m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Z(c);for(auto&a:Z)for(auto&x:a)cin>>x;sort(Z.begin(),Z.end());
 unordered_map<U,int,Hash>literal,classes;vector<U>reps;vector<int>count;vector<array<int,5>>membership;membership.reserve(c);U B[5][3];int op=-1,ot=-1;long long tests=0;auto start=chrono::steady_clock::now();
 for(auto[p,t,x]:Z){if(p!=op||t!=ot){memset(B,0,sizeof B);for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];for(int j=0;j<5;j++)B[j][F[v][j]]|=U(1)<<drop[j][v];}op=p;ot=t;}
  array<int,5>A;for(int j=0;j<5;j++){U q=B[j][F[x][j]]|(U(1)<<drop[j][x]);auto it=literal.find(q);int id;if(it==literal.end()){U key=canonical(q);auto y=classes.find(key);if(y==classes.end()){id=reps.size();reps.push_back(key);count.push_back(0);classes[key]=id;}else id=y->second;literal[q]=id;}else id=it->second;A[j]=id;count[id]++;}
  membership.push_back(A);tests++;if(tests%50000==0)cout<<"tests "<<tests<<" literal slices "<<literal.size()<<" classes "<<reps.size()<<" transforms "<<transformations<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 ofstream o("/tmp/a373-parent-five-slice-orbit-classes.txt"),out("/tmp/a373-parent-five-slice-orbit-membership.txt");vector<int>I(reps.size());iota(I.begin(),I.end(),0);sort(I.begin(),I.end(),[&](int a,int b){return count[a]>count[b];});
 for(int i:I){o<<i<<" "<<count[i]<<" ";vector<int>v;for(int x=0;x<81;x++)if(reps[i]>>x&1)v.push_back(x);o<<v.size();for(int x:v)o<<" "<<x;o<<"\n";}
 for(int i=0;i<c;i++){auto z=Z[i];out<<z[0]<<" "<<z[1]<<" "<<z[2];for(int x:membership[i])out<<" "<<x;out<<"\n";}
 cout<<"END tests "<<tests<<" literal slices "<<literal.size()<<" exact classes "<<reps.size()<<" transforms "<<transformations<<" top counts";for(int i=0;i<min(10,(int)I.size());i++)cout<<" "<<count[I[i]];cout<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
