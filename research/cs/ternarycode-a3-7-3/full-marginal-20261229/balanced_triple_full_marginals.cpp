// Full centered oriented pair marginal arrays and mixed cubic moment from
// every balanced three-dimensional deficit cube. Coordinate types sorted.
#include<bits/stdc++.h>
using namespace std;int b[3][3],p[3][9],t[27];set<array<int,7>>out;long long cnt=0;
int norm(int a,int b,int c){return a*a+b*b+c*c-a*b-a*c-b*c;}
void leaf(){int a[3],center[3],perm[3][3];for(int i=0;i<3;i++){int m[3]={36-b[i][0],36-b[i][1],36-b[i][2]};a[i]=(norm(m[0],m[1],m[2])-1)/3;center[i]=(m[1]+2*m[2])%3;int z=center[i],x=(z+1)%3,y=(z+2)%3;if(m[x]>m[y])swap(x,y);perm[i][z]=0;perm[i][x]=1;perm[i][y]=2;}if(a[0]>a[1]||a[1]>a[2])return;array<int,7>v{};for(int i=0;i<3;i++)v[i]=a[i];int k=0;for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){int id=0;for(int x=0;x<3;x++)for(int y=0;y<3;y++){int n=p[k][3*x+y];id|=n<<(2*(3*perm[i][x]+perm[j][y]));}v[3+k]=id;k++;}int cub=0;for(int j=0;j<27;j++)if(t[j])cub-=perm[0][j/9]*perm[1][j/3%3]*perm[2][j%3];v[6]=(cub%3+3)%3;out.insert(v);cnt++;}
void go(int i,int rem){if(rem==0){leaf();return;}for(int j=i;j<=27-rem;j++){int x=j/9,y=j/3%3,z=j%3;b[0][x]++;b[1][y]++;b[2][z]++;p[0][3*x+y]++;p[1][3*x+z]++;p[2][3*y+z]++;t[j]=1;go(j+1,rem-1);t[j]=0;b[0][x]--;b[1][y]--;b[2][z]--;p[0][3*x+y]--;p[1][3*x+z]--;p[2][3*y+z]--;}}
int main(){go(0,8);cerr<<"sorted balanced arrays "<<cnt<<" oriented pair/cubic types "<<out.size()<<"\n";for(auto&a:out){for(int v:a)cout<<v<<" ";cout<<"\n";}}
