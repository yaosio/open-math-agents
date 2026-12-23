#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
int main(int argc,char**argv){uint32_t N=argc>1?std::stoul(argv[1]):50000000;std::vector<uint32_t>s(N+1,1);for(uint32_t d=2;d<=N;d++)for(uint32_t n=d;n<=N;n+=d)s[n]+=d;using U=__uint128_t;
 const int P=16,Q=10; U f[P+1]={},g[Q+1]={};for(int d=1;d<=P;d++)f[d]=17*f[d-1]+1;for(int d=1;d<=Q;d++)g[d]=101*g[d-1]+1;uint32_t first[P+1][Q+1][4][4]={};
 for(uint32_t h=1;h<=N;h++){if(h%17==0||h%101==0||s[h]%101)continue;int j=0,k=0;uint32_t z=s[h];while(z%17==0){z/=17;j++;}while(z%101==0){z/=101;k++;}if(j>=4||k>=4)continue;uint32_t debt=h/std::gcd(h,s[h]);for(int d=2;d<=P;d++)for(int e=2;e<=Q;e++)if(!first[d][e][k][j]&&(f[d]*g[e])%debt==0){first[d][e][k][j]=h;std::cout<<d<<" "<<e<<" "<<k<<" "<<j<<" "<<h<<" "<<s[h]<<" "<<debt<<"\n";}}
 std::cerr<<"tested "<<N<<" (positive only)\n";}
