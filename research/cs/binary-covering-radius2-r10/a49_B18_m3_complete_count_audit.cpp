#include<bits/stdc++.h>
using namespace std; using U=uint64_t;
int V[57];U w[6],w2[15];long long total=0,valid=0;
void check(U m){total++;
 for(U v:w)if(__builtin_popcountll(v&m)<2)return;
 for(U v:w2)if(!(v&m))return;
 valid++;
}
void dfs(int lo,int k,U m){if(!k){check(m);return;}for(int j=lo;j<=57-k;j++)dfs(j+1,k-1,m|(1ULL<<V[j]));}
int main(){int k=0;for(int q=1;q<64;q++)if(__builtin_popcount(q)>1){V[k++]=q;for(int j=0;j<6;j++)if(q>>j&1)w[j]|=1ULL<<q;}assert(k==57);
 k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)w2[k++]=w[i]^w[j];dfs(0,6,0);cout<<total<<" "<<valid<<endl;}
