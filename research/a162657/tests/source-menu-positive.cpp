#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
int main(int argc,char**argv){uint32_t N=argc>1?std::stoul(argv[1]):50000000;std::vector<uint32_t>s(N+1,1);for(uint32_t d=2;d<=N;d++)for(uint32_t n=d;n<=N;n+=d)s[n]+=d;
 const int DMAX=9,QMAX=8,PMAX=8; uint64_t F[DMAX+1]={};uint64_t G=0;for(int d=1;d<=DMAX;d++){G=101*G+1;F[d]=G;}uint32_t first[DMAX+1][QMAX+1][PMAX+1]={};
 for(uint32_t h=1;h<=N;h++){if(h%17==0||h%101==0||(!(s[h]%17==0)&&!(s[h]%101==0)&&h!=1))continue;int j=0,k=0;uint32_t z=s[h];while(z%17==0){z/=17;j++;}while(z%101==0){z/=101;k++;}if(j>PMAX||k>QMAX)continue;uint32_t debt=h/std::gcd(h,s[h]);for(int d=2;d<=DMAX;d++)if(!first[d][k][j]&&F[d]%debt==0){first[d][k][j]=h;std::cout<<d<<" "<<k<<" "<<j<<" "<<h<<" "<<s[h]<<" "<<debt<<" "<<F[d]<<"\n";}}
 std::cerr<<"tested "<<N<<" (positive only)\n";}
