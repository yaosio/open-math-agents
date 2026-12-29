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
#include <unordered_set>
#include <vector>
using P=std::array<int,10>;using U=unsigned __int128;using B=uint64_t;
struct Orb{P rep;int z;};
struct Block{std::vector<P>rows;std::vector<int>ids;};
int fact[11];
int rankp(const P&a){int r=0;unsigned seen=0;for(int i=0;i<10;i++){r+=(a[i]-std::popcount(seen&((1u<<a[i])-1)))*fact[9-i];seen|=1u<<a[i];}return r;}
std::string str(const P&p){std::string s;for(int x:p)s+='0'+x;return s;}
P unstr(const std::string&s){P p;for(int i=0;i<10;i++)p[i]=s[i]-'0';return p;}
P conj(const P&g,const P&s){P p;for(int i=0;i<10;i++)p[g[i]]=g[s[i]];return p;}
U mask(const P&p){U m=0;for(int i=0;i<10;i++)m|=U(1)<<(10*i+p[i]);return m;}
int lowbit(U x){uint64_t a=x;return a?std::countr_zero(a):64+std::countr_zero((uint64_t)(x>>64));}
struct Row{U m;P p;int id;};
struct Candidate{B m;std::vector<P>p;};
struct Collect{
 const std::vector<Row>&rows;std::mt19937_64&rng;std::unordered_map<B,int>&lookup;std::vector<Candidate>&blocks;
 long long nodes=0,cap;int limit,added=0;P anchor;B anchorBit;std::vector<int>chosen;
 void dfs(U rest,const std::vector<int>&cand,int need,B used){
   if(added>=limit||nodes>=cap)return;
   if(need==0){
     if(rest==0&&!lookup.contains(used)){
       Candidate c{used,{anchor}};for(int i:chosen)c.p.push_back(rows[i].p);assert(c.p.size()==9&&std::popcount(used)==9);lookup[used]=blocks.size();blocks.push_back(std::move(c));added++;
     }return;
   }
   nodes++;
   if(cand.size()<(size_t)need)return;
   int counts[100]={};B allids=0;
   for(int i:cand){auto&r=rows[i];allids|=1ULL<<r.id;for(U z=r.m;z;z&=z-1)counts[lowbit(z)]++;}
   if(std::popcount(allids)<need)return;
   int mn=INT32_MAX,cell=-1;
   for(U z=rest;z;z&=z-1){int c=lowbit(z);if(counts[c]<mn){mn=counts[c];cell=c;if(!mn)return;}}
   std::vector<int>options;
   for(int i:cand)if(rows[i].m&(U(1)<<cell))options.push_back(i);
   std::shuffle(options.begin(),options.end(),rng);
   for(int i:options){
      auto&r=rows[i];chosen.push_back(i);std::vector<int>next;next.reserve(cand.size());
      for(int j:cand){auto&s=rows[j];if(s.id!=r.id&&!(s.m&r.m))next.push_back(j);}
      dfs(rest^r.m,next,need-1,used|(1ULL<<r.id));chosen.pop_back();
      if(added>=limit||nodes>=cap)return;
   }
 }
};
struct Exact{
 const std::vector<Candidate>&v;const std::unordered_map<B,int>&lookup;
 std::array<std::vector<int>,64>idx;long long nodes=0,cap=4000000;std::vector<int>chosen;std::unordered_set<B>dead;
 Exact(const std::vector<Candidate>&x,const std::unordered_map<B,int>&l):v(x),lookup(l){for(int i=0;i<(int)v.size();i++)for(B z=v[i].m;z;z&=z-1)idx[std::countr_zero(z)].push_back(i);}
 bool dfs(B rest){
   if(!rest)return true;if(++nodes>cap)return false;if(dead.contains(rest))return false;
   int n=std::popcount(rest);
   if(n==9){auto it=lookup.find(rest);if(it==lookup.end())return false;chosen.push_back(it->second);return true;}
   // Last two blocks: a single membership lookup for each eligible first block.
   int pivot=std::countr_zero(rest);for(B z=rest;z;z&=z-1){int j=std::countr_zero(z);if(idx[j].size()<idx[pivot].size())pivot=j;}
   if(n==18){for(int k:idx[pivot])if((v[k].m&rest)==v[k].m){auto it=lookup.find(rest^v[k].m);if(it!=lookup.end()){chosen.push_back(k);chosen.push_back(it->second);return true;}}dead.insert(rest);return false;}
   size_t mn=SIZE_MAX;std::vector<int>best;
   if(n<=36){
      for(int k:idx[pivot])if((v[k].m&rest)==v[k].m)best.push_back(k);
   }else for(B z=rest;z;z&=z-1){
     int j=std::countr_zero(z);std::vector<int>a;for(int k:idx[j])if((v[k].m&rest)==v[k].m)a.push_back(k);
     if(a.size()<mn){mn=a.size();best=std::move(a);if(!mn){dead.insert(rest);return false;}}
   }
   for(int k:best){chosen.push_back(k);if(dfs(rest^v[k].m))return true;chosen.pop_back();if(nodes>cap)return false;}dead.insert(rest);return false;
 }
};
int main(int argc,char**argv){
 // group reps ids resume output seed sec pool-size
 fact[0]=1;for(int i=1;i<=10;i++)fact[i]=fact[i-1]*i;
 std::vector<P>H;std::ifstream gi(argv[1]);std::string s;while(gi>>s)H.push_back(unstr(s));
 std::vector<Orb>O;std::ifstream ro(argv[2]);int id,size,z;while(ro>>id>>s>>size>>z){O.push_back({unstr(s),z});int tmp;for(int i=0;i<z;i++)ro>>tmp;}
 std::vector<int32_t>ids(fact[10]);std::ifstream io(argv[3],std::ios::binary);io.read((char*)ids.data(),ids.size()*4);
 std::vector<char>used(O.size());std::ifstream pre(argv[4]);std::string line;std::vector<std::string>reserved;std::vector<Block>old;
 while(std::getline(pre,line)){if(line.empty()||line[0]=='#')continue;std::istringstream in(line);std::vector<P>rows;while(in>>s)rows.push_back(unstr(s));assert(rows.size()==9);std::set<int>covered;
  for(auto&p:rows){int i=ids[rankp(p)];assert(i>=0);covered.insert(i);}
  bool special=false;for(int i:covered){assert(!used[i]);used[i]=1;if(O[i].z>1)special=true;}
  if(special)reserved.push_back(line);else{assert(covered.size()==9);old.push_back({rows,std::vector<int>(covered.begin(),covered.end())});}
 }
 std::vector<int>missing;for(int i=0;i<(int)O.size();i++)if(!used[i]){assert(O[i].z==1);missing.push_back(i);}
 std::mt19937_64 rng(argc>6?std::stoull(argv[6]):55);
 int duration=argc>7?std::stoi(argv[7]):240,sz=argc>8?std::stoi(argv[8]):54;
 assert(sz<=63&&sz%9==0&&missing.size()<=sz);
 auto start=std::chrono::steady_clock::now();auto secs=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
 U full=0;for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(a!=b)full|=U(1)<<(10*a+b);
 std::cout<<"Missing "<<missing.size()<<" pool target "<<sz<<std::endl;
 int run=0;
 while(secs()<duration){
   std::vector<int>ord(old.size());std::iota(ord.begin(),ord.end(),0);std::shuffle(ord.begin(),ord.end(),rng);
   int un=(sz-missing.size())/9;std::set<int>released(ord.begin(),ord.begin()+un);std::vector<int>pool=missing;
   for(int i:released)for(int j:old[i].ids)pool.push_back(j);
   assert((int)pool.size()==sz&&std::set<int>(pool.begin(),pool.end()).size()==pool.size());
   std::shuffle(pool.begin(),pool.end(),rng);
   std::vector<Row>rows;for(int i=0;i<sz;i++)for(auto&g:H){P p=conj(g,O[pool[i]].rep);rows.push_back({mask(p),p,i});}
   std::unordered_map<B,int>lookup;std::vector<Candidate>blocks;
   // Seed with released, already-valid blocks to aid exact cover.
   std::unordered_map<int,int>local;for(int i=0;i<sz;i++)local[pool[i]]=i;
   for(int i:released){B b=0;for(int j:old[i].ids)b|=1ULL<<local[j];lookup[b]=blocks.size();blocks.push_back({b,old[i].rows});}
   B target=(1ULL<<sz)-1;
   int prev=0;
   for(int pass=0;pass<5&&secs()<duration;pass++){
     for(int i=0;i<sz&&secs()<duration;i++){
       P anchor=O[pool[i]].rep;U rm=full^mask(anchor);std::vector<int>cand;for(int j=0;j<(int)rows.size();j++)if(rows[j].id!=i&&!(rows[j].m&mask(anchor)))cand.push_back(j);
       // Incrementally sample new perfect sets rather than restarting an exact-cover search.
       Collect c{rows,rng,lookup,blocks,0,500000,650,0,anchor,1ULL<<i,{}};
       c.dfs(rm,cand,8,1ULL<<i);
       if(i%5==0||i==sz-1||blocks.size()-prev>=1000){prev=blocks.size();std::cout<<"RUN "<<run<<" pass "<<pass<<" anchor "<<i<<" collected "<<blocks.size()<<" time "<<secs()<<std::endl;
         if(blocks.size()<4000 || (i%5!=0 && i!=sz-1))continue;
         {std::ofstream dump(std::string(argv[5])+".pool");
           dump<<"pool";for(int q:pool)dump<<" "<<q;dump<<"\nreleased";for(int k:released)dump<<" "<<k;dump<<"\n";
           for(auto&v:blocks){dump<<v.m;for(auto&p:v.p)dump<<" "<<str(p);dump<<"\n";}}
         Exact e(blocks,lookup);e.cap=3000000;if(e.dfs(target)){
           std::ofstream out(argv[5]);for(auto&l:reserved)out<<l<<"\n";for(int k=0;k<(int)old.size();k++)if(!released.contains(k)){for(auto&p:old[k].rows)out<<str(p)<<" ";out<<"\n";}
           for(int k:e.chosen){for(auto&p:blocks[k].p)out<<str(p)<<" ";out<<"\n";}
           std::cout<<"COMPLETE exact cover on "<<sz<<" orbit IDs, candidate blocks "<<blocks.size()<<", cover nodes "<<e.nodes<<", time "<<secs()<<std::endl;return 0;}
       }
     }
   }
   run++;
 }
 std::cout<<"TIME CAP no complete exact cover, time "<<secs()<<std::endl;return 2;
}
