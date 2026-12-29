// Independent exact small shadow bound: no 13 distinct cubic triples on7
// have at most19 containing quadruples. No external KK theorem needed.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;U M[35];uint64_t nodes=0;int maxsize=0;
void dfs(int at,int k,U m){nodes++;maxsize=max(maxsize,k);assert(k<13);for(int i=at;i<35;i++){U z=m|M[i];if(__builtin_popcountll(z)<=19)dfs(i+1,k+1,z);}}
int main(){vector<int>T,Q;for(int m=0;m<128;m++){int w=__builtin_popcount(m);if(w==3)T.push_back(m);if(w==4)Q.push_back(m);}for(int i=0;i<35;i++)for(int j=0;j<35;j++)if((T[i]&Q[j])==T[i])M[i]|=1ull<<j;dfs(0,0,0);cout<<"VERIFIED max cubic support with <=19 shadow "<<maxsize<<" nodes "<<nodes<<endl;assert(maxsize==12);}
