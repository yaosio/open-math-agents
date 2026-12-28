// Independent direct enumeration for small n (validation only, not the algorithm).
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){int n=atoi(argv[1]);if(n<1||n>7)return 1;int ix[7][7]={},E=0,T=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)ix[i][j]=E++;
 vector<uint64_t> tri(E);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){uint64_t z=1ull<<T++;tri[ix[i][j]]|=z;tri[ix[i][k]]|=z;tri[ix[j][k]]|=z;}
 vector<vector<uint64_t>> count(E+1,vector<uint64_t>(T+1));uint64_t g=0,t=0;count[0][0]++;for(uint64_t i=1;i<(1ull<<E);i++){int k=__builtin_ctzll(i);g^=1ull<<k;t^=tri[k];++count[__builtin_popcountll(g)][__builtin_popcountll(t)];}
 cout<<"edges,odd_triples,labelled_graphs\n";for(int i=0;i<=E;i++)for(int j=0;j<=T;j++)if(count[i][j])cout<<i<<','<<j<<','<<count[i][j]<<'\n';
}
