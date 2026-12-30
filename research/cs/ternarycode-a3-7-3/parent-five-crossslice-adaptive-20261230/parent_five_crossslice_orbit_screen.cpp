// Lift independently DRAT-verified minimal 19-point projected obstructions
// through full ternary Hamming isometries. Every occurrence in a projected100
// set extending valid99 must contain the added point, so root at that point.
// Batch all candidates with same added point and intersect literal occupancy
// bitsets. This accounts for all isometric occurrences of these templates.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using Key=vector<int>;
int F[243][5],W[2187][7],plusx[243][243];vector<Key>pat;
int id(const array<int,5>&a){int x=0;for(int z:a)x=3*x+z;return x;}
int main(int argc,char**argv){
 for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;}
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3,z/=3;}
 for(int x=0;x<243;x++)for(int v=0;v<243;v++){array<int,5>a;for(int j=0;j<5;j++)a[j]=(F[x][j]+F[v][j])%3;plusx[x][v]=id(a);}
 ifstream r(argv[1]);int n;set<Key> patterns;
 while(r>>n){Key P(n);for(int&w:P)r>>w;auto old=patterns.size();
  for(int root:P){array<int,5>p{0,1,2,3,4};do{for(int s=0;s<32;s++){
   Key B(n);int k=0;for(int w:P){array<int,5>a;for(int i=0;i<5;i++)a[i]=((F[w][p[i]]-F[root][p[i]]+3)%3)*(1+((s>>i)&1))%3;B[k++]=id(a);}sort(B.begin(),B.end());assert(B[0]==0);patterns.insert(B);
  }}while(next_permutation(p.begin(),p.end()));}
  cout<<"normalized masks added "<<patterns.size()-old<<" cumulative "<<patterns.size()<<endl;
 }
 pat.assign(patterns.begin(),patterns.end());if(argc==4){ifstream g(argv[2]);set<int>ids;int p,t,x,j;while(g>>p>>t>>x>>j)ids.insert(j);ofstream f(argv[3]);for(int j:ids){f<<j<<" "<<pat[j].size();for(int v:pat[j])f<<" "<<v;f<<"\n";}return 0;}if(argc==3){ofstream f(argv[2]);for(auto &a:pat){f<<a.size();for(int v:a)f<<" "<<v;f<<"\n";}return 0;}int m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Z[243];for(int i=0;i<c;i++){array<int,3>a;for(int&z:a)cin>>z;Z[a[2]].push_back(a);}
 ofstream out("/tmp/a373-parent-five-crossslice-orbit-survivors.txt"),cert("/tmp/a373-parent-five-crossslice-orbit-matches.txt");
 long long tests=0,hits=0,work=0;
 for(int x=0;x<243;x++){
  int n=Z[x].size(),q=(n+63)/64;if(!n)continue;
  vector<vector<U>>B(243,vector<U>(q));vector<U>active(q,~0ULL);if(n%64)active.back()=(1ULL<<(n%64))-1;
  for(int i=0;i<n;i++){auto [p,t,z]=Z[x][i];assert(z==x);for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];B[v][i/64]|=1ULL<<(i%64);}B[x][i/64]|=1ULL<<(i%64);}
  vector<int>freq(243);for(int v=0;v<243;v++)for(U u:B[v])freq[v]+=__builtin_popcountll(u);
  int left=n;
  for(int j=0;j<(int)pat.size()&&left;j++){
   vector<int>A;for(int i=1;i<(int)pat[j].size();i++)A.push_back(plusx[x][pat[j][i]]);
   // Test rare vertices first; all required vertices must occur.
   sort(A.begin(),A.end(),[&](int a,int b){return freq[a]<freq[b];});if(!freq[A[0]])continue;
   for(int k=0;k<q;k++){U u=active[k];if(!u)continue;for(int v:A){u&=B[v][k];work++;if(!u)break;}if(!u)continue;active[k]&=~u;
    while(u){int i=64*k+__builtin_ctzll(u);u&=u-1;assert(i<n);auto [p,t,y]=Z[x][i];cert<<p<<" "<<t<<" "<<y<<" "<<j<<"\n";hits++;left--;}
   }
  }
  for(int k=0;k<q;k++)for(U u=active[k];u;u&=u-1){int i=64*k+__builtin_ctzll(u);auto z=Z[x][i];out<<z[0]<<" "<<z[1]<<" "<<z[2]<<"\n";}
  tests+=n;if(x%10==0)cout<<"prefix "<<x<<" tests "<<tests<<" hits "<<hits<<" word intersections "<<work<<endl;
 }
 cout<<"END tests "<<tests<<" hits "<<hits<<" survivors "<<tests-hits<<" work "<<work<<endl;
}
