#include <bits/stdc++.h>
using namespace std;
int a[9],rmax,lo,hi; long long leaves=0;map<tuple<int,int,int>,int>M;
int ex(int n){int q=n/3,r=n%3;return ((3-r)*q*q+r*(q+1)*(q+1)-7*n+36)/2;}
int norm(int s,int t,int u){return s*s+t*t+u*u-s*t-s*u-t*u;}
void go(int i,int s,int c){if(i==9){if(s!=100)return;int x=norm(a[0]+a[1]+a[2],a[3]+a[4]+a[5],a[6]+a[7]+a[8]),y=norm(a[0]+a[3]+a[6],a[1]+a[4]+a[7],a[2]+a[5]+a[8]);if((x-1)%3||(y-1)%3)abort();int f=-10004-2*(x+y);for(int n:a)f+=9*n*n;if(f<0||f%6)abort();x=(x-1)/3;y=(y-1)/3;if(x>y)swap(x,y);auto k=make_tuple(x,y,c);if(!M.count(k)||f/6<M[k])M[k]=f/6;leaves++;return;}
 for(int n=lo;n<=hi;n++){int d=ex(n);if(c+d>rmax||s+n+lo*(8-i)>100||s+n+hi*(8-i)<100)continue;a[i]=n;go(i+1,s+n,c+d);}}
int main(int ac,char**av){rmax=atoi(av[1]);lo=0;while(ex(lo)>rmax)lo++;hi=27;while(ex(hi)>rmax)hi--;go(0,0,0);cerr<<"range "<<lo<<" "<<hi<<" leaves "<<leaves<<" entries "<<M.size()<<"\n";for(auto [k,v]:M){auto[x,y,r]=k;cout<<x<<" "<<y<<" "<<r<<" "<<v<<"\n";}}
