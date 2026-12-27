#include<bits/stdc++.h>
using namespace std;int W[8],sg[8][8];vector<int>vals[8];set<array<int,8>>P[128];long long trials=0,integ=0,valid=0;
void dfs(int u){if(u==8){trials++;int n[8];for(int x=0;x<8;x++){int v=0;for(int j=0;j<8;j++)v+=W[j]*sg[x][j];if(v<0||v%8)return;n[x]=v/8;}integ++;
 array<int,8> m={};m[0]=-127;for(int x:n)m[0]+=x*(x-1)/2;if(m[0]<0)return;for(int q=1;q<8;q++){m[q]=-128;for(int x=0;x<8;x++)if(x<(x^q))m[q]+=n[x]*n[x^q];if(m[q]<0)return;}
 int k=0;for(int j=1;j<8;j++)if(W[j]%3==0)k|=1<<(j-1);P[k].insert(m);valid++;return;}
 for(int x:vals[u]){W[u]=x;dfs(u+1);}
}
int main(){W[0]=50;for(int x=0;x<8;x++)for(int u=0;u<8;u++)sg[x][u]=1-2*__builtin_parity(x&u);for(int c=0;c<8;c++){for(int u=1;u<8;u++){vals[u].clear();int g=__builtin_parity(c&u);for(int w=-16;w<=16;w+=2)if(((w%4+4)%4)==(g?0:2))vals[u].push_back(w);}dfs(1);}
 long long unique=0;int nonempty=0,mx=0;for(int k=0;k<128;k++){if(P[k].size())nonempty++;mx=max(mx,(int)P[k].size());unique+=P[k].size();for(auto m:P[k]){cout<<k;for(int x:m)cout<<" "<<x;cout<<"\n";}}
 cerr<<"Walsh trials "<<trials<<" integral "<<integ<<" cover feasible "<<valid<<" unique projected excess "<<unique<<" patterns "<<nonempty<<" max group "<<mx<<endl;
}
