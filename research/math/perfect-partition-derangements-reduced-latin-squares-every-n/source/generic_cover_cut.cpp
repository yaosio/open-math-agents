#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using P=std::array<int,10>;
using R=std::array<unsigned,10>;
struct Orb{P rep;int z;};
int fact[11];
int rankp(const P&a){
    int r=0;unsigned seen=0;
    for(int i=0;i<10;i++){r+=(a[i]-std::popcount(seen&((1u<<a[i])-1)))*fact[9-i];seen|=1u<<a[i];}return r;
}
std::string str(const P&p){std::string s;for(int x:p)s+='0'+x;return s;}
P unstr(const std::string&s){P p;for(int i=0;i<10;i++)p[i]=s[i]-'0';return p;}
struct Block{std::vector<P>rows;std::vector<int>ids;};
struct Search{
  const std::vector<int32_t>&ids;const std::vector<Orb>&O;std::vector<char>&used;
  std::mt19937_64&rng; long long leaves=0,cap; Block result;
  bool solve(int anchor){
    result.rows={O[anchor].rep};result.ids={anchor};used[anchor]=1;
    R r;for(int i=0;i<10;i++)r[i]=1023u&~((1u<<i)|(1u<<O[anchor].rep[i]));
    if(blockdfs(r,8))return true;
    used[anchor]=0;return false;
  }
  bool blockdfs(const R&r,int d){
    if(!d)return true;
    if(leaves>=cap)return false;
    P p;return matchdfs(r,d,p,0,0);
  }
  bool matchdfs(const R&r,int d,P&p,unsigned done,unsigned taken){
    if(leaves>=cap)return false;
    if(done==1023){
      leaves++;
      int id=ids[rankp(p)];
      if(id<0||used[id]||O[id].z!=1)return false;
      used[id]=1;result.rows.push_back(p);result.ids.push_back(id);
      R next=r;for(int i=0;i<10;i++)next[i]&=~(1u<<p[i]);
      if(blockdfs(next,d-1))return true;
      result.rows.pop_back();result.ids.pop_back();used[id]=0;
      return false;
    }
    int best=-1,minc=11;unsigned choices=0;
    for(unsigned s=1023u&~done;s;s&=s-1){
      int i=std::countr_zero(s);unsigned avail=r[i]&~taken;int c=std::popcount(avail);
      if(!c)return false;
      if(c<minc){best=i;minc=c;choices=avail;if(c==1)break;}
    }
    int order[10],n=0;for(unsigned s=choices;s;s&=s-1)order[n++]=std::countr_zero(s);
    // Random traversal, especially for the high-degree residual graph.
    if(n>1)std::shuffle(order,order+n,rng);
    for(int k=0;k<n;k++){int j=order[k];p[best]=j;if(matchdfs(r,d,p,done|(1u<<best),taken|(1u<<j)))return true;if(leaves>=cap)return false;}
    return false;
  }
};
int main(int argc,char**argv){
    // reps, id map, special blocks, output, seed, duration seconds
    fact[0]=1;for(int i=1;i<=10;i++)fact[i]=fact[i-1]*i;
    std::vector<Orb>O;std::ifstream ro(argv[1]);int id,size,z;std::string s;while(ro>>id>>s>>size>>z){O.push_back({unstr(s),z});int tmp;for(int i=0;i<z;i++)ro>>tmp;}
    std::vector<int32_t>ids(fact[10]);std::ifstream io(argv[2],std::ios::binary);io.read((char*)ids.data(),ids.size()*4);
    std::vector<char>used(O.size());std::ifstream pre(argv[3]);std::string line;std::vector<std::string>reserved;
    while(std::getline(pre,line)){if(line.empty()||line[0]=='#')continue;std::istringstream in(line);std::vector<P>rows;while(in>>s)rows.push_back(unstr(s));assert(rows.size()==9);std::set<int>covered;
      for(auto&p:rows){int i=ids[rankp(p)];assert(i>=0);covered.insert(i);}
      for(int i:covered){assert(!used[i]);used[i]=1;}reserved.push_back(line);}
    for(int i=0;i<(int)O.size();i++)if(!used[i]&&O[i].z!=1){std::cerr<<"UNCOVERED SPECIAL "<<i<<" z="<<O[i].z<<"\n";return 1;}
    std::mt19937_64 rng(argc>5?std::stoull(argv[5]):19);
    int duration=argc>6?std::stoi(argv[6]):240;
    auto start=std::chrono::steady_clock::now();
    auto secs=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    std::vector<Block>blocks,best;
    auto remainList=[&]{std::vector<int>r;for(int i=0;i<(int)O.size();i++)if(!used[i])r.push_back(i);return r;};
    int original=remainList().size();assert(original%9==0);
    std::cout<<"generic orbit IDs "<<original<<" blocks "<<original/9<<std::endl;
    auto save=[&]{std::ofstream out(argv[4]);for(auto&l:reserved)out<<l<<"\n";for(auto&b:best){for(auto&p:b.rows)out<<str(p)<<" ";out<<"\n";}};
    int fails=0,repacks=0;long long attempts=0,totalLeaves=0;
    while(secs()<duration){
      if(blocks.size()>best.size()){
        best=blocks;if(best.size()%10==0||original-9*best.size()<180){
          std::cout<<"BEST "<<best.size()<<"/"<<original/9<<" remain "<<original-9*best.size()<<" total leaves "<<totalLeaves<<" time "<<secs()<<std::endl;save();
        }
      }
      auto remaining=remainList(); if(argc>7 && remaining.size()<=std::stoul(argv[7])){best=blocks;save();std::cout<<"CUT remainder "<<remaining.size()<<" time "<<secs()<<std::endl;return remaining.empty()?0:3;}
      if(remaining.empty()){best=blocks;save();std::cout<<"COMPLETE time "<<secs()<<" attempts "<<attempts<<" leaves "<<totalLeaves<<std::endl;return 0;}
      std::shuffle(remaining.begin(),remaining.end(),rng);
      long long cap=remaining.size()>300?100000:remaining.size()>100?1000000:3000000;
      if(remaining.size()<=36)cap=12000000;
      Search search{ids,O,used,rng,0,cap,{}};attempts++;
      if(search.solve(remaining[0])){
        totalLeaves+=search.leaves;blocks.push_back(std::move(search.result));fails=0;continue;
      }
      totalLeaves+=search.leaves;fails++;
      std::cout<<"FAIL rem "<<remaining.size()<<" anchor "<<remaining[0]<<" leaves "<<search.leaves<<" time "<<secs()<<std::endl;
      if(fails>=2&&!blocks.empty()){
        int count=std::min((int)blocks.size(),remaining.size()>100?2:remaining.size()>36?3:5);
        for(int j=0;j<count;j++){int i=rng()%blocks.size();for(int id:blocks[i].ids)used[id]=0;std::swap(blocks[i],blocks.back());blocks.pop_back();}
        fails=0;repacks++;
        std::cout<<"REPACK "<<count<<" blocks; now "<<remainList().size()<<" remain; attempt "<<repacks<<std::endl;
      }
    }
    if(blocks.size()>best.size())best=blocks;save();
    std::cout<<"TIME CAP best "<<best.size()<<"/"<<original/9<<" leaves "<<totalLeaves<<" seconds "<<secs()<<std::endl;return 2;
}
