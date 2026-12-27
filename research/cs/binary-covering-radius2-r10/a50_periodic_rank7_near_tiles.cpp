#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
U M[64],coverBy[64];int K,weight;long long nodes=0,leaves=0;set<U>R;vector<int>S;
inline int pc(U x){return __builtin_popcountll(x);}
U canonical(U x){U best=x;for(U t=x;t;t&=t-1){int a=__builtin_ctzll(t);U y=0;for(U s=x;s;s&=s-1)y|=1ULL<<(__builtin_ctzll(s)^a);best=min(best,y);}return best;}
void rec(U covered,U allowed,U chosen,int left){nodes++;if(nodes>100000000)return;
 if(covered==~0ULL){
  // Keep only inclusion-minimal covers. Supersets of smaller covers are unnecessary.
  for(U z=chosen;z;z&=z-1){int rm=__builtin_ctzll(z);U C=0;for(U p=chosen&~(1ULL<<rm);p;p&=p-1)C|=M[__builtin_ctzll(p)];if(C==~0ULL)return;}
  leaves++;R.insert(canonical(chosen));return;
 }
 if(!left)return;int rem=64-pc(covered);if(rem>8*left)return;
 int bestg=0;for(U z=allowed;z;z&=z-1){int a=__builtin_ctzll(z);bestg=max(bestg,pc(M[a]&~covered));}
 if(rem>bestg*left)return;
 U C=0;int best=99;for(U d=~covered;d;d&=d-1){int x=__builtin_ctzll(d);U t=allowed&coverBy[x];int n=pc(t);if(n<best){best=n;C=t;if(n<=1)break;}}
 if(!C)return;
 // For uncovered x, at least one candidate is chosen; branch on its first chosen candidate.
 vector<pair<int,int>>L;for(U z=C;z;z&=z-1){int a=__builtin_ctzll(z);L.emplace_back(-pc(M[a]&~covered),a);}sort(L.begin(),L.end());
 for(auto [g,a]:L){U b=1ULL<<a;allowed&=~b;if(rem+g>8*(left-1))continue;rec(covered|M[a],allowed,chosen|b,left-1);if(nodes>100000000)return;}
}
int main(int argc,char**argv){weight=atoi(argv[1]);K=atoi(argv[2]);int A[8]={0,1,2,4,8,16,32,(1<<weight)-1};for(int p=0;p<64;p++)for(int x:A){M[p]|=1ULL<<(p^x);coverBy[p^x]|=1ULL<<p;}
 rec(M[0],~1ULL,1,K-1);
 map<int,int>hist;for(U x:R){hist[pc(x)]++;cout<<"KEEP "<<pc(x)<<" ";for(U z=x;z;z&=z-1)cout<<__builtin_ctzll(z)<<",";cout<<endl;}
 cerr<<"weight "<<weight<<" K "<<K<<" nodes "<<nodes<<" cap "<<(nodes>100000000)<<" leaves "<<leaves<<" canonical "<<R.size()<<endl;for(auto [n,k]:hist)cerr<<"size "<<n<<" count "<<k<<endl;
}
