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
using P=std::array<int,10>;using U=unsigned __int128;
struct Orb{P rep;int z;};
int fact[11];
int rankp(const P&a){int r=0;unsigned seen=0;for(int i=0;i<10;i++){r+=(a[i]-std::popcount(seen&((1u<<a[i])-1)))*fact[9-i];seen|=1u<<a[i];}return r;}
std::string str(const P&p){std::string s;for(int x:p)s+='0'+x;return s;}
P unstr(const std::string&s){P p;for(int i=0;i<10;i++)p[i]=s[i]-'0';return p;}
P conj(const P&g,const P&s){P p;for(int i=0;i<10;i++)p[g[i]]=g[s[i]];return p;}
U mask(const P&p){U m=0;for(int i=0;i<10;i++)m|=U(1)<<(10*i+p[i]);return m;}
int lowbit(U x){uint64_t a=x;return a?std::countr_zero(a):64+std::countr_zero((uint64_t)(x>>64));}
struct Row{U m;P p;int id;};
struct Block{std::vector<P>rows;std::vector<int>ids;};
struct Solver{
 const std::vector<Row>&rows;std::vector<int>&pool;std::mt19937_64&rng;U full;
 long long nodes=0,cap;std::vector<int>chosen;bool exact_ids;std::set<int>required;
 bool dfs(U rest,const std::vector<int>&cand,int need){
   if(need==0)return rest==0;
   if(++nodes>cap||cand.size()<(size_t)need)return false;
   // Count availability for every uncovered directed edge. MRV includes orbit IDs
   // only when every remaining orbit must occur in this block.
   int counts[100]={};std::map<int,int>idcounts;
   for(int i:cand){auto&r=rows[i];for(U z=r.m;z;z&=z-1)counts[lowbit(z)]++;if(exact_ids)idcounts[r.id]++;}
   int mn=INT32_MAX,cell=-1,reqid=-1;
   for(U z=rest;z;z&=z-1){int c=lowbit(z);if(counts[c]<mn){mn=counts[c];cell=c;if(!mn)return false;}}
   if(exact_ids){for(int id:required){int c=idcounts[id];if(c<mn){mn=c;reqid=id;cell=-1;if(!mn)return false;}}}
   std::vector<int>options;
   for(int i:cand){if((reqid>=0&&rows[i].id==reqid)||(cell>=0&&(rows[i].m&(U(1)<<cell))))options.push_back(i);}
   std::shuffle(options.begin(),options.end(),rng);
   for(int i:options){
      auto&r=rows[i];chosen.push_back(i);if(exact_ids)required.erase(r.id);
      std::vector<int>next;next.reserve(cand.size());
      for(int j:cand){auto&s=rows[j];if(s.id!=r.id&&!(s.m&r.m))next.push_back(j);}
      if(dfs(rest^r.m,next,need-1))return true;
      if(exact_ids)required.insert(r.id);chosen.pop_back();
      if(nodes>cap)return false;
   }
   return false;
 }
};
int main(int argc,char**argv){
 // group, reps, ids, resume blocks, output, seed, seconds
 fact[0]=1;for(int i=1;i<=10;i++)fact[i]=fact[i-1]*i;
 std::vector<P>H;std::ifstream gi(argv[1]);std::string s;while(gi>>s)H.push_back(unstr(s));
 std::vector<Orb>O;std::ifstream ro(argv[2]);int id,size,z;while(ro>>id>>s>>size>>z){O.push_back({unstr(s),z});int tmp;for(int i=0;i<z;i++)ro>>tmp;}
 std::vector<int32_t>ids(fact[10]);std::ifstream io(argv[3],std::ios::binary);io.read((char*)ids.data(),ids.size()*4);
 std::vector<char>used(O.size());std::ifstream pre(argv[4]);std::string line;std::vector<std::string>reserved;std::vector<Block>blocks,best;
 while(std::getline(pre,line)){if(line.empty()||line[0]=='#')continue;std::istringstream in(line);std::vector<P>rows;while(in>>s)rows.push_back(unstr(s));assert(rows.size()==9);std::set<int>covered;
   for(auto&p:rows){int i=ids[rankp(p)];assert(i>=0);covered.insert(i);}
   bool special=false;for(int i:covered){assert(!used[i]);used[i]=1;if(O[i].z>1)special=true;}
   if(special)reserved.push_back(line);
   else {assert(covered.size()==9);blocks.push_back({rows,std::vector<int>(covered.begin(),covered.end())});}
 }
 for(int i=0;i<(int)O.size();i++)if(!used[i]&&O[i].z!=1){std::cerr<<"UNCOVERED SPECIAL "<<i<<" z="<<O[i].z<<"\n";return 1;}
 std::vector<std::vector<Row>>byId(O.size());
 auto rowset=[&](int id)->const std::vector<Row>&{auto&v=byId[id];if(v.empty()){assert(O[id].z==1);for(auto&g:H){P p=conj(g,O[id].rep);v.push_back({mask(p),p,id});}}return v;};
 std::mt19937_64 rng(argc>6?std::stoull(argv[6]):25);int duration=argc>7?std::stoi(argv[7]):200;
 auto start=std::chrono::steady_clock::now();auto secs=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 auto remainList=[&]{std::vector<int>r;for(int i=0;i<(int)O.size();i++)if(!used[i])r.push_back(i);return r;};
 int original=remainList().size()+9*blocks.size();assert(original%9==0);
 std::cout<<"generic "<<blocks.size()<<"/"<<original/9<<" remain "<<remainList().size()<<std::endl;
 best=blocks;
 auto save=[&]{std::ofstream out(argv[5]);for(auto&l:reserved)out<<l<<"\n";for(auto&b:best){for(auto&p:b.rows)out<<str(p)<<" ";out<<"\n";}};
 U full=0;for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(a!=b)full|=U(1)<<(10*a+b);
 int fails=0,repacks=0;long long attempts=0,totalNodes=0;
 save();
 while(secs()<duration){
   if(blocks.size()>best.size()){best=blocks;std::cout<<"BEST "<<best.size()<<"/"<<original/9<<" remaining "<<original-9*best.size()<<" time "<<secs()<<std::endl;save();}
   auto remaining=remainList();if(argc>8 && remaining.size()<=std::stoul(argv[8])){best=blocks;save();std::cout<<"CUT remainder "<<remaining.size()<<" time "<<secs()<<std::endl;return remaining.empty()?0:3;}if(remaining.empty()){best=blocks;save();std::cout<<"COMPLETE time "<<secs()<<" attempts "<<attempts<<" nodes "<<totalNodes<<std::endl;return 0;}
   std::shuffle(remaining.begin(),remaining.end(),rng);
   int anchor=remaining[0];P p=O[anchor].rep;U rest=full^mask(p);
   std::vector<Row>rows;std::vector<int>cand;
   for(int id:remaining)if(id!=anchor)for(auto&r:rowset(id))if(!(r.m&mask(p))){cand.push_back(rows.size());rows.push_back(r);}
   long long cap=remaining.size()>=27?200000:100000;
   Solver solve{rows,remaining,rng,full,0,cap,{},remaining.size()==9,{}};
   if(solve.exact_ids)for(int id:remaining)if(id!=anchor)solve.required.insert(id);
   attempts++;
   if(solve.dfs(rest,cand,8)){
      Block b{{p},{anchor}};for(int i:solve.chosen){b.rows.push_back(rows[i].p);b.ids.push_back(rows[i].id);}
      for(int id:b.ids){assert(!used[id]);used[id]=1;}blocks.push_back(std::move(b));fails=0;
      totalNodes+=solve.nodes;std::cout<<"SOLVED block rem "<<remainList().size()<<" nodes "<<solve.nodes<<" time "<<secs()<<std::endl;
   }else{
      totalNodes+=solve.nodes;fails++;
      std::cout<<"FAIL rem "<<remaining.size()<<" anchor "<<anchor<<" nodes "<<solve.nodes<<" time "<<secs()<<std::endl;
      int threshold=remaining.size()==9?1:2;
      if(fails>=threshold&&!blocks.empty()){
        int count=std::min((int)blocks.size(),remaining.size()==9?3:remaining.size()<=27?2:3);
        // Prefer releasing the most recent blocks so the hard final residual can mix.
        for(int j=0;j<count;j++){
          int i=(j==0)?(int)blocks.size()-1:rng()%blocks.size();
          for(int id:blocks[i].ids)used[id]=0;std::swap(blocks[i],blocks.back());blocks.pop_back();
        }
        fails=0;repacks++;std::cout<<"REPACK "<<count<<" now "<<remainList().size()<<" remain; attempt "<<repacks<<std::endl;
      }
   }
 }
 if(blocks.size()>best.size())best=blocks;save();
 std::cout<<"TIME CAP best "<<best.size()<<"/"<<original/9<<" nodes "<<totalNodes<<" seconds "<<secs()<<std::endl;return 2;
}
