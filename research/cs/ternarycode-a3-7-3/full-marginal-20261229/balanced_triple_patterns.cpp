// Enumerate exact balanced 3-coordinate marginals: n_abc=4−t_abc,
// exactly eight binary deficits. Record compatible three pair options.
#include<bits/stdc++.h>
using namespace std;int t[27],b[3][3],p[3][9];set<array<int,9>>out;long long cnt=0;
int norm(int a,int b,int c){return a*a+b*b+c*c-a*b-a*c-b*c;}
void leaf(){int a[3],center[3];for(int i=0;i<3;i++){int x=36-b[i][0],y=36-b[i][1],z=36-b[i][2];a[i]=(norm(x,y,z)-1)/3;center[i]=(y+2*z)%3;}if(a[0]>a[1]||a[1]>a[2])return;array<int,9>v{};for(int i=0;i<3;i++)v[i]=a[i];int k=0;for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){int f=0,q=0;for(int x=0;x<3;x++)for(int y=0;y<3;y++){int n=12-p[k][3*x+y];f+=n*n;q+=(x-center[i])*(y-center[j])*n;}f=(9*f-10004-2*(1+3*a[i]+1+3*a[j]))/6;v[3+2*k]=f;v[4+2*k]=(q%3+3)%3!=0;k++;}out.insert(v);cnt++;}
void go(int i,int rem){if(rem==0){leaf();return;}for(int j=i;j<=27-rem;j++){int x=j/9,y=j/3%3,z=j%3;b[0][x]++;b[1][y]++;b[2][z]++;p[0][3*x+y]++;p[1][3*x+z]++;p[2][3*y+z]++;go(j+1,rem-1);b[0][x]--;b[1][y]--;b[2][z]--;p[0][3*x+y]--;p[1][3*x+z]--;p[2][3*y+z]--;}}
int main(){go(0,8);cerr<<"sorted balanced arrays "<<cnt<<" joint pair patterns "<<out.size()<<"\n";for(auto&a:out){for(int v:a)cout<<v<<" ";cout<<"\n";}}
