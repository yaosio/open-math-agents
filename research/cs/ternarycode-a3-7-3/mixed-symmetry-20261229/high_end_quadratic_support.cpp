// Unconditional high E3 endpoint: min 2(F2+F3)+F4+2F7 from centered Q.
// Lower bound independent signs on each small support; full7 nonzero degree2 polynomial hit>=16 pairs.
#include<bits/stdc++.h>
#include<immintrin.h>
using namespace std;int cost[5][64][3],E[7][7];struct Support{int n,m,c;};vector<Support>S[36];int w[5]={0,0,2,2,1},p[7];
int ch(int q){return q==1?2:q==2?1:0;}int md(int a){return (a%3+3)%3;}
int main(int ac,char**av){int cap=atoi(av[1]);for(int n=2;n<=4;n++){vector<pair<int,int>>E;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.emplace_back(i,j);for(int m=0;m<(1<<E.size());m++)for(int c=0;c<3;c++){vector<int>L;for(int j=0;j<(int)E.size();j++)if(m>>j&1)L.push_back(j);int v=99;for(int sg=0;sg<1<<L.size();sg++){int u=0;for(int s=0;s<(1<<(n-1));s++){int q=c;for(int j=0;j<(int)L.size();j++){auto[a,b]=E[L[j]];q+=(((s<<1)>>a&1)^((s<<1)>>b&1)^(sg>>j&1))?-1:1;}u+=ch(md(q));}v=min(v,u);}cost[n][m][c]=v;}}
 int j=0;for(int i=0;i<7;i++)for(int k=i+1;k<7;k++)E[i][k]=j++;
 vector<pair<int,int>>sub;for(int s=0;s<128;s++)if(__builtin_popcount(s)>=2&&__builtin_popcount(s)<=4){int m=0;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)if((s>>i&1)&&(s>>j&1))m|=1<<E[i][j];sub.push_back({s,m});}
 function<void(int,int)>go=[&](int i,int at){if(i<7){for(int j=at;j<3;j++)p[i]=j,go(i+1,j);return;}int total=accumulate(p,p+7,0);vector<Support>V;int lb=total%3?32:0;for(auto[s,m]:sub){int n=__builtin_popcount(s),c=0;for(int j=0;j<7;j++)if(s>>j&1)c+=p[j];c%=3;V.push_back({n,m,c});int v=99;for(int k=0;k<1<<__builtin_popcount(m);k++)v=min(v,cost[n][k][c]);lb+=w[n]*v;}if(lb>cap)return;int best=999,cnt=0;vector<int>graphs;for(int m=0;m<1<<21;m++){if(!total&&!m)continue;int v=m?32:2*64*ch(total%3);if(v>cap)continue;for(auto u:V){int k=_pext_u32(m,u.m);v+=w[u.n]*cost[u.n][k][u.c];if(v>cap)break;}if(v<=cap){best=min(best,v);cnt++;if(graphs.size()<20000)graphs.push_back(m);}}
 cout<<"diag ";for(int q:p)cout<<q;cout<<" lb "<<lb<<" min "<<best<<" survive "<<cnt<<"\n";for(int m:graphs)cout<<"GRAPH "<<m<<"\n";};go(0,0);}
