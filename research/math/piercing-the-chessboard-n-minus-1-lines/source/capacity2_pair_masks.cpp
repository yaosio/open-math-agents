// Exact triple transversability table, no trace catalog. Output N*N rows,
// each ceil(N/8) bytes, little-endian point bitset. Endpoints themselves
// are excluded, because only distinct third points are used by greedy.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <vector>
#include <iostream>
int main(int argc,char**argv){
 if(argc!=3)return 2;int n=std::atoi(argv[1]),N=n*n,B=(N+7)/8;
 std::vector<unsigned char>T((size_t)N*N*B);long long good=0;
 auto comp=[n](int i,int j){return (i%n-j%n)*(i/n-j/n)>0;};
 auto dist=[n](int i,int j){return std::abs(i%n-j%n)+std::abs(i/n-j/n);};
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
  if(comp(i,j))continue;
  auto*P=&T[((size_t)i*N+j)*B];auto*Q=&T[((size_t)j*N+i)*B];
  for(int r=0;r<N;r++){
   if(i==r||j==r||comp(i,r)||comp(j,r))continue;
   int det=std::abs((j%n-i%n)*(r/n-i/n)-(j/n-i/n)*(r%n-i%n));
   int d=std::max({dist(i,j),dist(i,r),dist(j,r)});
   if(det<d){P[r/8]|=1u<<(r%8);Q[r/8]|=1u<<(r%8);good++;}
  }
 }
 std::ofstream f(argv[2],std::ios::binary);f.write((char*)T.data(),T.size());
 std::cerr<<"points "<<N<<" table bytes "<<T.size()<<" pair-third "<<good<<"\n";
}
