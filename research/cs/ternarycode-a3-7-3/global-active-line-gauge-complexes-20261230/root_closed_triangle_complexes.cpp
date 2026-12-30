// Enumerate all closed 2-cycles in the complete seven-coordinate triangle complex.
// Basis: boundaries of the 20 tetrahedra containing coordinate 0. Each
// nonzero-support triangle not containing 0 occurs uniquely in a basis
// vector, and any remaining cycle supported on triangles containing 0
// is zero (coefficient of its nonzero-coordinate pair). Thus 2^20 exhaustive.
// Require every used pair exactly twice and connected triangular dual.
// F=2 mod4 yields sign parity contradiction if nonfull faces independent.
#include<bits/stdc++.h>
using namespace std;using M=uint64_t;
int main(){
 vector<array<int,3>>T;map<array<int,3>,int>id;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++){id[{a,b,c}]=T.size();T.push_back({a,b,c});}
 vector<M>B;for(auto q:T)if(q[0]){auto[a,b,c]=q;B.push_back((1ULL<<id[q])|(1ULL<<id[{0,a,b}])|(1ULL<<id[{0,a,c}])|(1ULL<<id[{0,b,c}]));}assert(B.size()==20);
 vector<M>pairs;for(int a=0;a<7;a++)for(int b=a+1;b<7;b++){M z=0;for(int i=0;i<35;i++)if(find(T[i].begin(),T[i].end(),a)!=T[i].end()&&find(T[i].begin(),T[i].end(),b)!=T[i].end())z|=1ULL<<i;pairs.push_back(z);}
 M z=0;map<int,long long>cnt,connected,maxsets;ofstream out("/tmp/a373-root-closed-complexes.txt");
 for(int i=1;i<(1<<20);i++){
  z^=B[__builtin_ctz(i)];int f=__builtin_popcountll(z);if(f%4!=2||f>14)continue;
  bool ok=true;for(M p:pairs)if(__builtin_popcountll(z&p)>2){ok=false;break;}if(!ok)continue;cnt[f]++;
  vector<int>F;for(int j=0;j<35;j++)if(z>>j&1)F.push_back(j);
  vector<int>A(f);for(M p:pairs)if(M q=z&p){assert(__builtin_popcountll(q)==2);int a=lower_bound(F.begin(),F.end(),__builtin_ctzll(q))-F.begin();q&=q-1;int b=lower_bound(F.begin(),F.end(),__builtin_ctzll(q))-F.begin();A[a]|=1<<b;A[b]|=1<<a;}
  assert(all_of(A.begin(),A.end(),[](int a){return __builtin_popcount((unsigned)a)==3;}));int seen=1;while(true){int q=seen;for(int k=0;k<f;k++)if(seen>>k&1)q|=A[k];if(q==seen)break;seen=q;}if(seen!=(1<<f)-1)continue;connected[f]++;
  // maximal independent sets in 3-regular dual graphs: these are possible
  // sets of size2 fibers. Any independent selection extends such a set.
  for(int q=1;q<(1<<f);q++){
   int cover=q;bool ind=true;for(int a=0;a<f;a++)if(q>>a&1){if(q&A[a]){ind=false;break;}cover|=A[a];}
   if(!ind||cover!=(1<<f)-1)continue;
   maxsets[f]++;M p=0;for(int a=0;a<f;a++)if(q>>a&1)p|=1ULL<<F[a];out<<z<<" "<<p<<"\n";
  }
 }
 for(auto[f,n]:cnt)cout<<f<<" faces closed "<<n<<" connected "<<connected[f]<<" maximal independent guards "<<maxsets[f]<<endl;
}
