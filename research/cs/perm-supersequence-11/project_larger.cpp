// Exact simultaneous projection onto every k-letter subset and every
// contiguous interval of the original word: shared worst greedy subset DP.
#include<bits/stdc++.h>
using namespace std;
int main(int ac,char**av){int K=atoi(av[1]);for(int arg=2;arg<ac;arg++){ifstream f(av[arg]);vector<int>w;int n=0;for(int x;f>>x;){w.push_back(x-1);n=max(n,x);}int L=w.size();if(n<K||n>22)continue;int M=1<<n;vector<vector<uint16_t>>N(L+2,vector<uint16_t>(n,L+1));for(int p=L-1;p>=0;p--){N[p]=N[p+1];N[p][w[p]]=p+1;}
 vector<vector<uint16_t>>pref(L+1,vector<uint16_t>(n));for(int p=0;p<L;p++){pref[p+1]=pref[p];pref[p+1][w[p]]++;}
 vector<int>mask;for(int m=1;m<M;m++)if(__builtin_popcount(m)<=K)mask.push_back(m);vector<uint16_t>D(M);int best=INT_MAX,bp=0,bq=0,bm=0;long long checks=0;auto t=chrono::steady_clock::now();
 // All subset DP states shared within a start. If start excludes its
 // first symbol, the corresponding projection repeats at next start.
 for(int p=0;p<L;p++){
  for(int m:mask){int z=0;for(int q=m;q;q&=q-1){int x=__builtin_ctz(q);z=max(z,int(N[D[m^(1<<x)]][x]));}D[m]=z;
   if(z>L||__builtin_popcount(m)!=K||!(m>>w[p]&1))continue;checks++;int len=0;
   for(int q=m;q;q&=q-1){int x=__builtin_ctz(q);len+=pref[z][x]-pref[p][x];}
   if(len<best){best=len;bp=p;bq=z;bm=m;if(best<=100)break;}
  }
  if(best<=100)break;
  // F_empty must be p, not zero.
  D[0]=p+1;
 }
 cout<<av[arg]<<" n "<<n<<" L "<<L<<" exact shortest projected window "<<best<<" checked "<<checks<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 if(best<INT_MAX){vector<int>rename(n,-1);int j=0;for(int i=0;i<n;i++)if(bm>>i&1)rename[i]=++j;string out=string("projected-")+av[arg];ofstream o(out);for(int i=bp;i<bq;i++)if(rename[w[i]]>=0)o<<rename[w[i]]<<" ";o<<"\n";if(best<=100){ofstream a("answer-projection.txt");for(int i=bp;i<bq;i++)if(rename[w[i]]>=0)a<<rename[w[i]]<<" ";a<<"\n";return 0;}}
}}
