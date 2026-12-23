#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
int main(int argc,char**argv){uint32_t N=argc>1?std::stoul(argv[1]):30000000;std::vector<uint32_t>s(N+1,1); for(uint32_t d=2;d<=N;d++){for(uint32_t n=d;n<=N;n+=d)s[n]+=d;}unsigned c=0;for(uint32_t h=1;h<=N;h++){if(h%17==0||h%101==0||s[h]%289||s[h]%4913==0||s[h]%101==0)continue;uint32_t D=h/std::gcd(h,s[h]);if(108%D==0){std::cout<<h<<" "<<s[h]<<" "<<D<<"\n";if(++c==20)break;}}std::cerr<<"tested "<<N<<" found "<<c<<"\n";}
