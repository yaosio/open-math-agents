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
#include <unordered_set>
#include <unordered_map>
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
 // group reps candidate-pool output seed seconds
 std::vector<P>H;std::ifstream gi(argv[1]);std::string s;while(gi>>s)H.push_back(unstr(s));
 std::vector<Orb>O;std::ifstream ro(argv[2]);int id,size,z;while(ro>>id>>s>>size>>z){O.push_back({unstr(s),z});int t;for(int i=0;i<z;i++)ro>>t;}
 std::ifstream in(argv[3]);std::string l;std::getline(in,l);std::istringstream pin(l);pin>>s;std::vector<int>pool;while(pin>>id)pool.push_back(id);assert(pool.size()==27);
 std::cout<<l<<"\n";std::getline(in,l);std::cout<<l<<"\n";
 struct C {uint64_t m;std::string rows;};std::vector<C>c;std::unordered_map<uint64_t,int>lookup;
 while(std::getline(in,l)){auto k=l.find(' ');if(k==std::string::npos)continue;uint64_t m=std::stoull(l.substr(0,k));assert(std::popcount(m)==9);if(!lookup.contains(m)){lookup[m]=c.size();c.push_back({m,l.substr(k+1)});}}
 U full=0;for(int i=0;i<10;i++)for(int j=0;j<10;j++)if(i!=j)full|=U(1)<<(10*i+j);
 std::vector<std::vector<Row>>byId(27);
 for(int j=0;j<27;j++)for(auto&g:H){P p=conj(g,O[pool[j]].rep);byId[j].push_back({mask(p),p,j});}
 std::mt19937_64 rng(argc>5?std::stoull(argv[5]):1);
 int duration=argc>6?std::stoi(argv[6]):120;
 auto start=std::chrono::steady_clock::now();auto secs=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 uint64_t target=(1ULL<<27)-1;std::vector<int>a,b;
 // Choose a common anchor in the first block; any exact cover has one block containing it.
 int counts[27]={};for(auto&r:c)for(uint64_t z=r.m;z;z&=z-1)counts[std::countr_zero(z)]++;
 int pivot=std::min_element(counts,counts+27)-counts;
 for(int i=0;i<(int)c.size();i++)((c[i].m&(1ULL<<pivot))?a:b).push_back(i);
 std::shuffle(a.begin(),a.end(),rng);std::shuffle(b.begin(),b.end(),rng);
 std::unordered_set<uint64_t>failed,tested;uint64_t queries=0,totalnodes=0,capped=0;
 for(int i:a)for(int j:b)if(!(c[i].m&c[j].m)){
   uint64_t missing=target^c[i].m^c[j].m;
   if(!tested.insert(missing).second)continue;
   if(secs()>duration){std::cout<<"TIME CAP queries "<<queries<<" complete failures "<<failed.size()<<" capped "<<capped<<" nodes "<<totalnodes<<" seconds "<<secs()<<std::endl;return 2;}
   if(auto it=lookup.find(missing);it!=lookup.end()) {
      std::ofstream out(argv[4]);out<<c[i].rows<<"\n"<<c[j].rows<<"\n"<<c[it->second].rows<<"\n";
      std::cout<<"COMPLETE by existing candidate after "<<queries<<" queries"<<std::endl;return 0;
   }
   queries++;
   // Fix one row by global conjugation of its H orbit; require all nine labels.
   int anchor=std::countr_zero(missing);P p=O[pool[anchor]].rep;U rest=full^mask(p);
   std::vector<Row>rows;std::vector<int>cand,required;
   for(uint64_t z=missing^(1ULL<<anchor);z;z&=z-1){
      int q=std::countr_zero(z);required.push_back(q);
      for(auto&r:byId[q])if((r.m&rest)==r.m){cand.push_back(rows.size());rows.push_back(r);}
   }
   Solver solve{rows,required,rng,full,0,200000,{},true,{}};
   for(int q:required)solve.required.insert(q);
   if(solve.dfs(rest,cand,8)){
      std::ofstream out(argv[4]);out<<c[i].rows<<"\n"<<c[j].rows<<"\n"<<str(p)<<" ";
      for(int ix:solve.chosen)out<<str(rows[ix].p)<<" ";out<<"\n";
      std::cout<<"COMPLETE exact complement after "<<queries<<" queries, "<<totalnodes+solve.nodes<<" nodes, "<<secs()<<" seconds"<<std::endl;return 0;
   }
   totalnodes+=solve.nodes;if(solve.nodes>solve.cap)capped++;else failed.insert(missing);
   if(queries%200==0)std::cout<<"queries "<<queries<<" failures "<<failed.size()<<" capped "<<capped<<" nodes "<<totalnodes<<" time "<<secs()<<std::endl;
 }
 std::cout<<"NO COMPLETION in this candidate-pair family; queries "<<queries<<" failures "<<failed.size()<<" capped "<<capped<<" time "<<secs()<<std::endl;return 2;
}
