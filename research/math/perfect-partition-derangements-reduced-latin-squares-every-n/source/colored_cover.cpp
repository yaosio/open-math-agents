#include <algorithm>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using B=uint64_t;
struct Cand{B m;std::string rows;};
struct Search {
 const std::vector<Cand>&v;
 const std::vector<std::vector<int>>& groups;
 const std::unordered_map<B,uint64_t>& pairs;
 std::vector<int> chosen;
 uint64_t nodes=0,cap=1000000;
 bool dfs(B rest,unsigned todo) {
   if(++nodes>cap)return false;
   if(!todo) {
      auto it=pairs.find(rest);
      if(it==pairs.end())return false;
      chosen.push_back(it->second>>32);chosen.push_back(uint32_t(it->second));return true;
   }
   // Cheapest current color class: only candidates contained in remaining orbit IDs.
   int pivot=-1;std::vector<int>best;
   for(unsigned b=todo;b;b&=b-1){
      int g=std::countr_zero(b);std::vector<int>a;
      for(int j:groups[g])if((v[j].m&rest)==v[j].m)a.push_back(j);
      if(a.empty())return false;
      if(pivot<0||a.size()<best.size()){pivot=g;best=std::move(a);}
   }
   for(int j:best) {
      chosen.push_back(j);
      if(dfs(rest^v[j].m,todo^(1u<<pivot)))return true;
      chosen.pop_back();
      if(nodes>cap)return false;
   }
   return false;
 }
};
int main(int argc,char**argv) {
 std::ifstream in(argv[1]);std::string l,w;std::getline(in,l);std::cout<<l<<"\n";std::istringstream pp(l);pp>>w;int t,n=0;while(pp>>t)n++;
 assert(n%9==0&&n<=63&&n>=18);int k=n/9;
 std::getline(in,l);std::cout<<l<<"\n";std::vector<Cand>v;
 while(std::getline(in,l)){
    auto q=l.find(' ');if(q==std::string::npos)continue;
    B b=std::stoull(l.substr(0,q));assert(std::popcount(b)==9);v.push_back({b,l.substr(q+1)});
 }
 auto start=std::chrono::steady_clock::now();
 auto secs=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 std::mt19937_64 rng(argc>3?std::stoull(argv[3]):1);
 int seconds=argc>4?std::stoi(argv[4]):90;
 uint64_t cap=argc>5?std::stoull(argv[5]):1500000;
 std::vector<int>all(n);std::iota(all.begin(),all.end(),0);
 B target=(1ULL<<n)-1;
 std::cout<<"coloring shortcut: "<<n<<" IDs, "<<k<<" colors, "<<v.size()<<" blocks"<<std::endl;
 for(int trial=0;secs()<seconds;trial++){
    std::shuffle(all.begin(),all.end(),rng);B A=0;
    int color[64];std::fill(color,color+64,-1);
    for(int j=0;j<k;j++){A|=1ULL<<all[j];color[all[j]]=j;}
    std::vector<std::vector<int>> groups(k);
    for(int i=0;i<(int)v.size();i++){
       B a=v[i].m&A;if(std::popcount(a)==1)groups[color[std::countr_zero(a)]].push_back(i);
    }
    if(std::any_of(groups.begin(),groups.end(),[](auto&g){return g.empty();}))continue;
    // Pair two smallest groups to minimize memory; scan the other groups.
    std::sort(groups.begin(),groups.end(),[](auto&a,auto&b){return a.size()>b.size();});
    for(auto&g:groups)std::shuffle(g.begin(),g.end(),rng);
    std::unordered_map<B,uint64_t>pairs;
    auto&a=groups[k-2];auto&b=groups[k-1];
    pairs.reserve((size_t)(a.size()*double(b.size())*.23));
    for(int i:a)for(int j:b)if(!(v[i].m&v[j].m))pairs.try_emplace(v[i].m|v[j].m,(uint64_t(i)<<32)|uint32_t(j));
    if(pairs.empty())continue;
    Search s{v,groups,pairs,{},0,cap};
    if(s.dfs(target,(1u<<(k-2))-1)){
      B u=0;std::ofstream out(argv[2]);
      for(int j:s.chosen){assert(!(u&v[j].m));u|=v[j].m;out<<v[j].rows<<"\n";}
      assert(u==target&&s.chosen.size()==(size_t)k);
      std::cout<<"COMPLETE trial "<<trial<<" pair unions "<<pairs.size()<<" nodes "<<s.nodes<<" time "<<secs()<<std::endl;return 0;
    }
    if(trial%5==0)std::cout<<"trial "<<trial<<" pair unions "<<pairs.size()<<" nodes "<<s.nodes<<" time "<<secs()<<std::endl;
 }
 std::cout<<"TIME CAP color search inconclusive"<<std::endl;return 2;
}
