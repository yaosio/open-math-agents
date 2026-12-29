#include <array>
#include <vector>
#include <iostream>
#include <algorithm>
#include <set>
using namespace std;int W[27][3],grp[27];vector<vector<int>>O;int V[11],F[3],best=0,need;bool edge[11][11];int dist(int a,int b){int d=0;for(int k=0;k<3;k++)d+=W[a][k]!=W[b][k];return d;}int rot(int a){return 9*W[a][1]+3*W[a][2]+W[a][0];}long long cnt=0;int maxM=0,maxD=0;array<int,11> maxim{};
bool ok(int a,int b){return max(a,b)<=6||a+b<=9;}
void dfs(int i,int s){if(i==11){if(s==need){cnt++;int m=0,d=0;for(int j=3;j<11;j++){if(O[j].size()!=3)abort();auto a=O[j][0];if(W[a][0]==W[a][1]||W[a][1]==W[a][2]||W[a][0]==W[a][2])m=max(m,V[j]);else d=max(d,V[j]);}maxM=max(maxM,m);maxD=max(maxD,d);}if(s>best){best=s;copy(V,V+11,maxim.begin());}return;}if(s>need)return;int ub=9;for(int j=0;j<i;j++)if(edge[i][j])while(ub>=0&&!ok(ub,V[j]))ub--;for(int v=0;v<=ub;v++){if(s+v+(10-i)*9<need)continue;V[i]=v;dfs(i+1,s+v);}}
int main(){for(int a=0;a<27;a++){int n=a;for(int i=2;i>=0;i--){W[a][i]=n%3;n/=3;}}for(int a:{0,13,26})O.push_back({a});for(int a=0;a<27;a++){int b=rot(a),c=rot(b);if(a<b&&a<c)O.push_back({a,b,c});}for(int i=0;i<11;i++)for(int j=0;j<11;j++)if(i!=j)for(int a:O[i])for(int b:O[j])if(dist(a,b)==1)edge[i][j]=1;
for(int f:{1,4,7}){need=(100-f)/3;for(int x=0;x<=3;x++)for(int y=x;y<=3;y++){int z=f-x-y;if(z<y||z>3)continue;F[0]=x;F[1]=y;F[2]=z;cnt=0;best=0;maxM=maxD=0;for(int p=0;p<=2;p++)for(int q=0;q<=2;q++)for(int r=0;r<=2;r++){V[0]=x+3*p;V[1]=y+3*q;V[2]=z+3*r;dfs(3,p+q+r);}cout<<"f="<<f<<" profile="<<x<<y<<z<<" feasible counts="<<cnt<<" maxM="<<maxM<<" maxD="<<maxD<<'\n';}}
}
