#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using W=uint64_t;
U T,O[128],I[128],by[128],conf[128],All=~U(0);int id;long long nodes,limit=10000000,leaves;vector<int>S;
int pc(U x){return __builtin_popcountll((W)x)+__builtin_popcountll((W)(x>>64));}
int first(U x){return (W)x?__builtin_ctzll((W)x):64+__builtin_ctzll((W)(x>>64));}
void dfs(U rem,U allow,U i1,U i2,int left,int centroid){nodes++;if(nodes>limit)return;if(!left){if(!rem&&i2==T&&centroid==0){leaves++;cout<<"SIGNED "<<id<<" ";for(int x:S)cout<<x<<",";cout<<endl;}return;}if(pc(rem)>16*left)return;
 U C=0;int best=999;for(U z=rem;z;z&=z-1){int p=first(z);U v=allow&by[p];int n=pc(v);if(n<best){best=n;C=v;if(n<=1)break;}}if(!C)return;
 while(C){U b=C&-C;C^=b;int p=first(b);if(I[p]&i2)continue;U j2=i2|(i1&I[p]),j1=i1|I[p];U A=allow&~conf[p]&~b;for(U z=A;z;z&=z-1){int q=first(z);if(I[q]&j2)A&=~(U(1)<<q);}S.push_back(p);dfs(rem^O[p],A,j1,j2,left-1,centroid^p);S.pop_back();if(nodes>limit)return;}
}
int main(){int a[16];id=0;while(cin>>a[0]){for(int i=1;i<16;i++)cin>>a[i];T=0;for(int x:a)T|=U(1)<<x;fill(by,by+128,0);for(int p=1;p<128;p++){U M=0;for(int x:a)M|=U(1)<<(x^p);O[p]=M&~T;I[p]=M&T;for(U z=O[p];z;z&=z-1)by[first(z)]|=U(1)<<p;}
 for(int p=1;p<128;p++){conf[p]=0;for(int q=1;q<128;q++)if(O[p]&O[q])conf[p]|=U(1)<<q;}
 nodes=leaves=0;S.clear();dfs(All^T,All^1,0,0,9,0);cerr<<"id "<<id++<<" nodes "<<nodes<<" cap "<<(nodes>limit)<<" leaves "<<leaves<<endl;
 }}
