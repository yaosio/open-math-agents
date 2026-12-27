// Given a verified 42-word seed, rule out (or find) improvements via <=K
// seed deletions. Enumerate supports only as supersets of at least one blocker
// set; candidate multiplicity count is a necessary condition before clique work.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;const U FULL=(1ULL<<42)-1;
constexpr U HIGH=0x8421084210ULL; constexpr U MOV=(1ULL<<40)-1;
U rot(U x){return ((x&MOV&~HIGH)<<1)|((x&HIGH)>>4)|(x&~MOV);}
U canon(U x){U r=x;for(int i=0;i<4;i++){x=rot(x);r=min(r,x);}return r;}
unsigned rotw(unsigned w){unsigned r=w&1;for(int q=1;q<=20;q+=5){unsigned a=w>>q&31;r|=((a<<1&31)|(a>>4))<<q;}return r;}
unsigned canonw(unsigned w){unsigned r=w;for(int i=0;i<4;i++){w=rotw(w);r=min(r,w);}return r;}
bool fixedWord;
struct W{unsigned w;U m;};vector<W> cand;unordered_map<U,vector<unsigned>> bymask;vector<unsigned>seed,answer;vector<U>supports;
void adds(U set,U free,int left){if(!left){U ca=canon(set);bool fixed=rot(set)==set;if(fixedWord&&set!=ca)return;int count=fixed&&!fixedWord?5:1;for(int j=0;j<count;j++)supports.push_back(ca);return;}while(__builtin_popcountll(free)>=left){U b=free&-free;free^=b;adds(set|b,free,left-1);}}
long long nodes=0;
bool clique(vector<unsigned> candidates,int need,vector<unsigned>&path){nodes++;if(!need){answer=path;return true;}while((int)candidates.size()>=need){unsigned w=candidates.back();candidates.pop_back();vector<unsigned>next;next.reserve(candidates.size());for(unsigned v:candidates)if(__builtin_popcount(v^w)>=10)next.push_back(v);path.push_back(w);if(clique(move(next),need-1,path))return true;path.pop_back();}return false;}
int main(int argc,char**argv){ifstream f(argv[1]);string s;while(f>>s)seed.push_back(stoul(s,nullptr,2));assert(seed.size()==42);for(int i=0;i<42;i++)assert(rotw(seed[i])==seed[i<40?(i/5*5+(i+1)%5):i]);assert(rot(HIGH)==0x0842108421ULL);ifstream g(argv[2]);unsigned w;U m;while(g>>w>>m){cand.push_back({w,m});bymask[m].push_back(w);}int startK=argc>3?atoi(argv[3]):3,endK=argc>4?atoi(argv[4]):8;
for(int k=startK;k<=endK;k++){auto t=chrono::steady_clock::now();supports.clear();for(auto [v,m]:cand){int d=__builtin_popcountll(m);if(d<=k&&v==canonw(v)){fixedWord=rotw(v)==v;adds(m,FULL^m,k-d);}}sort(supports.begin(),supports.end());long long distinct=0,eligible=0,degreePass=0,expanded=0,expandedDistinct=0,expandedEligible=0,expandedDegree=0;size_t maxC=0;nodes=0;
 for(size_t i=0,j;i<supports.size();i=j){U D=supports[i];j=upper_bound(supports.begin()+i+1,supports.end(),D)-supports.begin();distinct++;int orbit=rot(D)==D?1:5;expanded+=(j-i)*orbit;expandedDistinct+=orbit;if(j-i<=size_t(k))continue;eligible++;expandedEligible+=orbit;vector<unsigned>words;int deg[42]={};for(U sub=D;sub;sub=(sub-1)&D){auto it=bymask.find(sub);if(it!=bymask.end()){words.insert(words.end(),it->second.begin(),it->second.end());for(U b=sub;b;b&=b-1)deg[__builtin_ctzll(b)]+=it->second.size();}}
  assert(words.size()==j-i);maxC=max(maxC,words.size());bool ok=true;for(U b=D;b;b&=b-1)if(deg[__builtin_ctzll(b)]<2){ok=false;break;}if(!ok)continue;degreePass++;expandedDegree+=orbit;vector<unsigned>path;if(clique(move(words),k+1,path)){ofstream o("a21-binary-code/experiments/answer.txt");for(int a=0;a<42;a++)if(!(D>>a&1))o<<bitset<21>(seed[a])<<"\n";for(auto v:answer)o<<bitset<21>(v)<<"\n";cout<<"FOUND k="<<k<<" support="<<D<<"\n";return 0;}
 }
 cout<<"k="<<k<<" contributions="<<supports.size()<<" expandedContributions="<<expanded<<" distinct="<<distinct<<" expandedDistinct="<<expandedDistinct<<" eligible="<<eligible<<" expandedEligible="<<expandedEligible<<" degreePass="<<degreePass<<" expandedDegree="<<expandedDegree<<" maxCandidates="<<maxC<<" nodes="<<nodes<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n"<<flush;
 }
}
