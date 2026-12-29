#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using B=uint64_t;
struct Cand{B m;std::string rows;};
int main(int argc,char**argv){
 // Input is exact_pool's dump; on success output selected 6 literal blocks.
 std::ifstream in(argv[1]);std::string line;std::getline(in,line);std::cout<<line<<"\n";std::istringstream pp(line);std::string word;pp>>word;int t,n=0;while(pp>>t)n++;
 assert(n==54);std::getline(in,line);std::cout<<line<<"\n";
 std::vector<Cand>v;while(std::getline(in,line)){auto k=line.find(' ');if(k==std::string::npos)continue;B m=std::stoull(line.substr(0,k));assert(std::popcount(m)==9);v.push_back({m,line.substr(k+1)});}
 auto start=std::chrono::steady_clock::now();auto secs=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 std::mt19937_64 rng(argc>3?std::stoull(argv[3]):1);std::shuffle(v.begin(),v.end(),rng);
 int M=v.size();std::cout<<"candidate count "<<M<<std::endl;
 std::unordered_map<B,uint64_t>pairs; // one witness per 18-orbit union suffices
 pairs.reserve((size_t)(.08*M*(double)M));
 for(int i=0;i<M;i++)for(int j=i+1;j<M;j++)if(!(v[i].m&v[j].m))pairs.try_emplace(v[i].m|v[j].m,(uint64_t(i)<<32)|uint32_t(j));
 std::cout<<"pair unions "<<pairs.size()<<" time "<<secs()<<std::endl;
 B all=(1ULL<<n)-1;std::array<std::vector<int>,54>idx;
 for(int i=0;i<M;i++)for(B z=v[i].m;z;z&=z-1)idx[std::countr_zero(z)].push_back(i);
 long long trials=0,checks=0;int first=0;for(int b=1;b<n;b++)if(idx[b].size()<idx[first].size())first=b;
 // Choose two blocks; search remaining 36 with one anchored candidate pair
 // and a constant-time lookup of the complementary 18-set.
 for(int a:idx[first]){
   B rem=all^v[a].m;int p=std::countr_zero(rem);
   for(int b:idx[p])if((v[b].m&rem)==v[b].m){
     trials++;B r=rem^v[b].m;std::vector<int>sub;int q=std::countr_zero(r);
     for(int i=0;i<M;i++)if((v[i].m&r)==v[i].m)sub.push_back(i);
     for(int c:sub)if(v[c].m&(1ULL<<q))for(int d:sub)if(!(v[c].m&v[d].m)){
       checks++;auto it=pairs.find(r^v[c].m^v[d].m);if(it!=pairs.end()){
         int e=it->second>>32,f=uint32_t(it->second);
         std::array<int,6>ans{a,b,c,d,e,f};B cover=0;std::ofstream out(argv[2]);for(int j:ans){assert(!(cover&v[j].m));cover|=v[j].m;out<<v[j].rows<<"\n";}
         assert(cover==all);std::cout<<"COMPLETE after root pairs "<<trials<<" pair queries "<<checks<<" seconds "<<secs()<<std::endl;return 0;
       }
     }
     if(trials%10000==0)std::cout<<"trials "<<trials<<" checks "<<checks<<" seconds "<<secs()<<std::endl;
   }
 }
 std::cout<<"NO COVER OF EXPORTED POOL candidates "<<M<<" trials "<<trials<<" seconds "<<secs()<<std::endl;
}
