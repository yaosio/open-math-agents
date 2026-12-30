// Transfer independently verified constant-coordinate slice obstructions
// through 4D Hamming isometries. For every projected100 extending a valid
// projected99, look at its five slices through the added point. Every
// obstruction occurrence must contain that added point, so normalize there.
// Batch rooted literal incidences; no coloring/label assumptions.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=__uint128_t;
int F[243][5],W[2187][7],D[81][4],drop[5][243],plusx[81][81];
struct Rec{int z,j;M mask;};vector<Rec>R[81];vector<vector<int>>pat;
int main(int argc,char**argv){
 for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--)F[i][j]=z%3,z/=3;for(int j=0;j<5;j++){int x=0;for(int k=0;k<5;k++)if(k!=j)x=3*x+F[i][k];drop[j][i]=x;}}
 for(int i=0;i<81;i++){int z=i;for(int j=3;j>=0;j--)D[i][j]=z%3,z/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int x=0;for(int k=0;k<4;k++)x=3*x+(D[i][k]+D[j][k])%3;plusx[i][j]=x;}
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--)W[i][j]=z%3,z/=3;}
 ifstream in(argv[1]);set<vector<int>>patterns;int n;while(in>>n){vector<int>P(n);for(int&w:P)in>>w;auto old=patterns.size();
  for(int root:P){array<int,4>p{0,1,2,3};do{for(int s=0;s<16;s++){vector<int>B;for(int w:P){int x=0;for(int k=0;k<4;k++)x=3*x+((D[w][p[k]]-D[root][p[k]]+3)%3)*(1+((s>>k)&1))%3;B.push_back(x);}sort(B.begin(),B.end());assert(B[0]==0);patterns.insert(B);}}while(next_permutation(p.begin(),p.end()));}
  cout<<"core size "<<n<<" normalized new "<<patterns.size()-old<<" cumulative "<<patterns.size()<<endl;
 }
 pat.assign(patterns.begin(),patterns.end());if(argc==3){ofstream f(argv[2]);for(auto&a:pat){f<<a.size();for(int v:a)f<<" "<<v;f<<"\n";}return 0;}
 int m,c;cin>>n>>m>>c;vector<array<int,99>>P(n);vector<array<int,5>>T(m);for(auto&a:P)for(auto&x:a)cin>>x;for(auto&a:T)for(auto&x:a)cin>>x;vector<array<int,3>>Z(c);for(auto&a:Z)for(auto&x:a)cin>>x;sort(Z.begin(),Z.end());
 int oldp=-1,oldt=-1;M B[5][3];for(int i=0;i<c;i++){auto[p,t,x]=Z[i];if(p!=oldp||t!=oldt){memset(B,0,sizeof B);for(int w:P[p]){int v=0;for(int j:T[t])v=3*v+W[w][j];for(int j=0;j<5;j++)B[j][F[v][j]]|=M(1)<<drop[j][v];}oldp=p;oldt=t;}
  for(int j=0;j<5;j++){int y=drop[j][x];R[y].push_back({i,j,B[j][F[x][j]]|(M(1)<<y)});}
 }
 vector<char>closed(c);long long hits=0,work=0,tests=0;ofstream cert("/tmp/a373-parent-five-slice-orbit-matches.txt"),out("/tmp/a373-parent-five-slice-orbit-survivors.txt");
 for(int y=0;y<81;y++){
  vector<Rec>Q;for(auto r:R[y])if(!closed[r.z])Q.push_back(r);int n=Q.size(),q=(n+63)/64;if(!n)continue;
  vector<vector<U>>B(81,vector<U>(q));vector<U>active(q,~0ULL);if(n%64)active.back()=(1ULL<<(n%64))-1;
  vector<int>freq(81);for(int i=0;i<n;i++)for(int v=0;v<81;v++)if(Q[i].mask>>v&1){B[v][i/64]|=U(1)<<(i%64);freq[v]++;}
  for(int j=0;j<(int)pat.size();j++){
   auto&A=pat[j];vector<int>V;for(int i=1;i<(int)A.size();i++)V.push_back(plusx[y][A[i]]);
   sort(V.begin(),V.end(),[&](int a,int b){return freq[a]<freq[b];});if(!freq[V[0]])continue;
   for(int k=0;k<q;k++){U u=active[k];if(!u)continue;for(int v:V){u&=B[v][k];work++;if(!u)break;}if(!u)continue;active[k]&=~u;
    while(u){int i=64*k+__builtin_ctzll(u);u&=u-1;assert(i<n);auto z=Q[i];if(closed[z.z])continue;closed[z.z]=1;hits++;auto[p,t,x]=Z[z.z];cert<<p<<" "<<t<<" "<<x<<" "<<z.j<<" "<<y<<" "<<j<<"\n";}
   }
  }
  tests+=n;if(y%5==0)cout<<"added slice prefix "<<y<<" active slice tests "<<tests<<" candidate hits "<<hits<<" word intersections "<<work<<endl;
 }
 for(int i=0;i<c;i++)if(!closed[i]){auto z=Z[i];out<<z[0]<<" "<<z[1]<<" "<<z[2]<<"\n";}
 cout<<"END candidates "<<c<<" hits "<<hits<<" survivors "<<c-hits<<" active slice tests "<<tests<<" work "<<work<<endl;
}
