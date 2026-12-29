// Exact minimum number of nonzero pair/triple modular corrections needed
// to enforce all35 triple equations. Search pair supports <=6 only.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;struct P{U a,b;};const U ALL=(1ull<<35)-1;P add(P x,P y){U z=ALL&~(x.a|x.b),w=ALL&~(y.a|y.b);return{(x.a&w)|(z&y.a)|(x.b&y.b),(x.b&w)|(z&y.b)|(x.a&y.a)};}vector<pair<int,int>>E;vector<array<int,3>>T;U M[21];int v[7],best=7;long long nodes=0,solutions=0;
void dfs(int i,int k,P r){nodes++;int n=__builtin_popcountll(r.a|r.b);if(k+n<best){best=k+n;cerr<<"new min "<<best<<"\n";}if(k+n<=6)solutions++;if(k==6||k>=best)return; // one pair can change at most5 wrong triples; bound after maximum remaining moves
 if(k+n-4*(6-k)>6)return;
 for(int j=i;j<21;j++){dfs(j+1,k+1,add(r,{M[j],0}));dfs(j+1,k+1,add(r,{0,M[j]}));}}
void go(int i,int at){if(i<7){for(int j=at;j<3;j++)v[i]=j,go(i+1,j);return;}P r{};for(int k=0;k<35;k++){auto t=T[k];int q=(v[t[0]]+v[t[1]]+v[t[2]]+2)%3;if(q==1)r.a|=1ull<<k;else if(q==2)r.b|=1ull<<k;}dfs(0,0,r);}
int main(){for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){E.emplace_back(i,j);for(int k=j+1;k<7;k++)T.push_back({i,j,k});}for(int j=0;j<21;j++){auto[a,b]=E[j];for(int i=0;i<35;i++)if(find(T[i].begin(),T[i].end(),a)!=T[i].end()&&find(T[i].begin(),T[i].end(),b)!=T[i].end())M[j]|=1ull<<i;}go(0,0);cout<<"minimum modular correction supports (capped7) "<<best<<" nodes "<<nodes<<" solutions <=6 "<<solutions<<endl;}
