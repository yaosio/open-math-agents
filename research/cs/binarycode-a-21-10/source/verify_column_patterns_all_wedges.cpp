// Independent replay of allowed bit patterns: vertex counts, not triple clauses.
// Cycle test at leaves rather than in propagation; use exact uint32 masks.
#include <bits/stdc++.h>
using namespace std; using U=uint32_t;
int n,cap; U all; vector<U> G,cycles; vector<U> words; long long nodes;
bool put(U &yes,U &no,U a,U b){if((a&no)||(b&yes)||(a&b))return false;yes|=a;no|=b;return true;}
bool propagate(U&yes,U&no){
 for(;;){U old=yes|no;
  for(int j=0;j<n;j++)if(__builtin_popcount(G[j])>=2){
   U bit=1u<<j,ne=G[j]; int y=__builtin_popcount(ne&yes),z=__builtin_popcount(ne&no);
   if(y>=2&&!put(yes,no,0,bit))return false;
   if(z>=2&&!put(yes,no,bit,0))return false;
   if((bit&yes)&&y>=1&&!put(yes,no,0,ne&~(yes|no)))return false;
   if((bit&no)&&z>=1&&!put(yes,no,ne&~(yes|no),0))return false;
  }
  if((yes|no)==old)return true;
 }
}
void enumerate(U yes,U no){nodes++;if(!propagate(yes,no))return;int y=__builtin_popcount(yes),z=__builtin_popcount(no),k=max(y,min(n/2,n-z));if(n*n/4-k*(n-k)>cap)return;
 if((yes|no)==all){for(U c:cycles){int a=__builtin_popcount(c&yes);if(a!=3&&a!=4)return;}words.push_back(yes);return;}
 int score=-1,best=-1;
 for(U w=all&~(yes|no);w;w&=w-1){int j=__builtin_ctz(w);int s=__builtin_popcount(G[j]&(yes|no))*10+__builtin_popcount(G[j]);if(s>score)score=s,best=j;}
 U b=1u<<best;enumerate(yes|b,no);enumerate(yes,no|b);
}
void paths(int first,int last,int len,U seen){if(len==7){if(G[last]&(1u<<first)){cycles.push_back(seen);}return;}for(U v=G[last]&~seen;v;v&=v-1){int j=__builtin_ctz(v);if(j>first)paths(first,j,len+1,seen|(1u<<j));}}
int main(int argc,char**argv){ifstream f(argv[1]),p(argv[2]);string l;long long total=0;int idx=0;auto start=chrono::steady_clock::now();while(f>>l){n=l[0]-63;G.assign(n,0);int t=0,m=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,t++)if((l[1+t/6]-63)>>(5-t%6)&1){G[i]|=1u<<j;G[j]|=1u<<i;m++;}all=(1u<<n)-1;cap=argc>3?atoi(argv[3]):21*(n*n/4)-10*n*(n-1)/2-6*m;cycles.clear();for(int i=0;i<n;i++)paths(i,i,1,1u<<i);sort(cycles.begin(),cycles.end());cycles.erase(unique(cycles.begin(),cycles.end()),cycles.end());words.clear();nodes=0;enumerate(0,1);int ii,c;assert(p>>ii>>c);assert(ii==idx);vector<U> given(c);for(U &v:given)assert(p>>v);sort(words.begin(),words.end());sort(given.begin(),given.end());assert(words==given);total+=words.size();idx++;if(idx%5000==0)cerr<<idx<<" graphs verified, "<<total<<" patterns\n";}cerr<<"VERIFIED "<<idx<<" graphs "<<total<<" patterns in "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" seconds\n";}

