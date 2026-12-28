// Independent exact count of joint failing ordered profile triples, sorted by
// baseline only. Uses bitsets over possible third profiles, not interval splitting.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
using namespace std;using U=uint64_t;
int main(int argc,char**argv){
 int pat=atoi(argv[1]),tar=atoi(argv[2]);
 ifstream f("tt3/results/local8bitset-"+to_string(pat)+".txt");
 vector<array<int,64>>p;long long freq;
 while(f>>freq){array<int,64>x;for(int&a:x)f>>a;p.push_back(x);}
 sort(p.begin(),p.end());int n=p.size(),W=(n+63)/64;
 vector<U>le[64][10],ge[9];for(int m=0;m<64;m++)for(int k=0;k<10;k++)le[m][k].assign(W,0);
 for(int k=0;k<9;k++)ge[k].assign(W,0);int lo[9][64];
 for(int k=0;k<9;k++)for(int m=0;m<64;m++)lo[k][m]=9;
 for(int i=0;i<n;i++){
  for(int m=0;m<64;m++)for(int k=p[i][m];k<10;k++)le[m][k][i/64]|=U(1)<<(i%64);
  for(int k=0;k<=p[i][0];k++){ge[k][i/64]|=U(1)<<(i%64);for(int m=0;m<64;m++)lo[k][m]=min(lo[k][m],p[i][m]);}
 }
 vector<array<int,3>>alloc;
 for(int a=0;a<64;a++)for(int b=0;b<64;b++)if(!(a&b))alloc.push_back({a,b,63^(a|b)});
 // Check balanced allocations first, then unbalanced. Correctness independent of order.
 sort(alloc.begin(),alloc.end(),[](auto&a,auto&b){
  auto score=[](auto&x){int a=__builtin_popcount(x[0]),b=__builtin_popcount(x[1]),c=__builtin_popcount(x[2]);return a*a+b*b+c*c;};
  return score(a)<score(b);
 });
 long long fail=0,pass=0,pruned=0,checked=0,pairs=0;
 vector<U>cand(W);
 long long rem[9]={};for(int k=0;k<9;k++)for(U w:ge[k])rem[k]+=__builtin_popcountll(w);
 for(auto&a:p)for(auto&b:p)if(a[0]<=b[0]){
  pairs++;int base=b[0];bool reject=false;int ceil[64];fill(ceil,ceil+64,8);
  for(auto q:alloc){
   int v=tar-1-a[q[0]]-b[q[1]];int m=q[2];
   if(v<lo[base][m]){reject=true;break;}
   ceil[m]=min(ceil[m],v);
  }
  if(reject){pruned++;pass+=rem[base];continue;}
  checked++;cand=ge[base];
  for(int m=0;m<64;m++)if(ceil[m]<8)for(int w=0;w<W;w++)cand[w]&=le[m][ceil[m]][w];
  long long z=0;for(auto w:cand)z+=__builtin_popcountll(w);fail+=z;pass+=rem[base]-z;
 }
 cout<<"pattern "<<pat<<" target "<<tar<<" pairs "<<pairs<<" pruned "<<pruned<<" checked "<<checked<<" fail "<<fail<<" pass "<<pass<<"\n";
}
