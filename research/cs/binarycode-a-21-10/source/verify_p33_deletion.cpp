// Independent replay of induced-subgraph deletion witnesses. Every graph
// either survives exactly once or contains a smaller impossible d16 graph.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;
int main(int argc,char**argv){ifstream f(argv[1]),s(argv[2]),c(argv[3]);string g,w;long long idx=0,i=-1,yes=0,no=0;U X=0;bool more=bool(c>>i>>X);
map<int,long long> counts;while(f>>g){assert(g[0]-63==23);if(more&&i==idx){assert(!(X>>23));int n=23-__builtin_popcount(X),p=0,k=0;
for(int a=1;a<23;a++)for(int b=0;b<a;b++,k++)if(!(X>>a&1)&&!(X>>b&1)&&((g[1+k/6]-63)>>(5-k%6)&1))p++;
map<int,int>cap{{21,29},{19,25},{17,22},{15,19},{13,16}};assert(cap.count(n)&&p>cap[n]);counts[n]++;no++;more=bool(c>>i>>X);}else{assert(s>>w&&w==g);yes++;}
idx++;}assert(!more&&!(s>>w));cout<<"VERIFIED "<<idx<<" graphs; witnesses "<<no<<", kept "<<yes<<"\n";for(auto [n,k]:counts)cout<<"m"<<n<<": "<<k<<"\n";}
