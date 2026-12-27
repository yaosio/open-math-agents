#include<bits/stdc++.h>
using namespace std;using V=vector<int>;int allow[11][2],a;int R[10],xr[1024],C[10],node[11];long long leaves=0;ofstream out;
int can(int x){return min(x,x^1023);}
bool test(int d,int r){int n=1<<d;for(int x=0;x<n;x++){int y=x|n,k=__builtin_popcount(y),gg=__builtin_parity(y&(((1<<a)-1)<<(10-a))),m=__builtin_popcount(xr[x]^r);if(!(allow[k][gg]>>m&1))return false;}for(int x=0;x<n;x++)xr[x+n]=xr[x]^r;return true;}
void search(int d){node[d]++;if(d==9){int r=xr[511];if((d>=10-a)==(d-1>=10-a)){V x={__builtin_popcount(r)},y={__builtin_popcount(R[d-1])};for(int j=0;j<d-1;j++){x.push_back(__builtin_popcount(r^R[j]));y.push_back(__builtin_popcount(R[d-1]^R[j]));}if(x<y)return;}if(!test(d,r))return;int h[1024]={};for(int j=0;j<10;j++){int p=0;for(int i=0;i<9;i++)p|=((R[i]>>j)&1)<<i;p|=((r>>j)&1)<<9;if(!p)return;h[p]++;int cap=9-(__builtin_popcount(p)==2);if(h[p]>cap)return;}leaves++;for(int p=0;p<1024;p++)for(int j=0;j<h[p];j++)out<<p<<" ";out<<endl;return;}
 // all columns with identical previous evaluation pattern are interchangeable
 map<int,int>G;for(int j=0;j<10;j++){int p=0;for(int i=0;i<d;i++)p|=((R[i]>>j)&1)<<i;G[p]|=1<<j;}
 V groups;for(auto [p,m]:G)groups.push_back(m);int ga=d>=10-a;
 function<void(int,int)>rec=[&](int i,int r){if(i==(int)groups.size()){if(!(allow[1][ga]>>__builtin_popcount(r)&1))return;if(d>0&&((d>=10-a)==(d-1>=10-a))){V x={__builtin_popcount(r)},y={__builtin_popcount(R[d-1])};for(int j=0;j<d-1;j++){x.push_back(__builtin_popcount(r^R[j]));y.push_back(__builtin_popcount(R[d-1]^R[j]));}if(x<y)return;}if(!test(d,r))return;R[d]=r;search(d+1);return;}int q=groups[i];rec(i+1,r);while(q){int b=q&-q;q-=b;r|=b;rec(i+1,r);}};
 rec(0,0);
}
int main(){int Rn;cin>>Rn;for(int root=0;root<Rn;root++){int g,M[4];cin>>g;for(int&x:M)cin>>x;for(int k=0;k<=10;k++)for(int ga=0;ga<2;ga++){int n;cin>>n;allow[k][ga]=0;for(int j=0;j<n;j++){int v[4];for(int&x:v)cin>>x;if(M[1]==10)allow[k][ga]|=1<<((10-v[1])/2);}}if(M[1]!=10)continue;allow[0][0]=1;allow[10][0]=1;
for(a=8;a<=10;a+=2){memset(node,0,sizeof node);memset(xr,0,sizeof xr);leaves=0;out.open("a50-t10-rank9-U1-ordered-g"+to_string(a)+".out");search(0);out.close();cout<<"a "<<a<<" nodes";for(int x:node)cout<<" "<<x;cout<<" hist "<<leaves<<endl;}}
}
