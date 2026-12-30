// Exact aggregate degree-four moments of mixed Delsarte forms within boxes.
// Input four_point_orbit_ambient_axes.cpp output; output tensor [orbit, form, form].
#include<bits/stdc++.h>
using namespace std;using I=long long;using Z=__int128_t;
int C(int n,int k){if(k<0||k>n)return 0;int r=1;for(int i=1;i<=k;i++)r=r*(n+1-i)/i;return r;}
int K(int n,int q,int k,int d){int r=0;for(int j=0;j<=k;j++){int x=C(d,j)*C(n-d,k-j);for(int t=0;t<k-j;t++)x*=q-1;r+=j%2?-x:x;}return r;}
void acc(I&z,Z a){Z w=Z(z)+a;assert(w>=numeric_limits<I>::min()&&w<=numeric_limits<I>::max());z=I(w);}
int main(int argc,char**argv){
 int r=stoi(argv[1]),b=stoi(argv[2]),t=7-r-b,m=(b+1)*(t+1);assert(r>=0&&b>=0&&t>=0);
 vector<pair<int,int>> masks;for(int a=0;a<128;a++)if(__builtin_popcount(a)==r)for(int q=0;q<128;q++)if(!(a&q)&&__builtin_popcount(q)==b)masks.push_back({a,q});
 int nv=2249;vector<I> T(size_t(nv)*m*m);vector<vector<vector<int>>> V(b+1,vector<vector<int>>(t+1,vector<int>(m)));
 for(int d=0;d<=b;d++)for(int e=0;e<=t;e++)for(int j=0;j<=b;j++)for(int k=0;k<=t;k++)V[d][e][j*(t+1)+k]=K(b,2,j,d)*K(t,3,k,e);
 int id,k;I amb;int count=0;while(cin>>id>>k>>amb){
  assert(id==count++);int ds[4][4]={};for(int x=0;x<k;x++)for(int y=0;y<x;y++)cin>>ds[x][y],ds[y][x]=ds[x][y];
  int W[4][7]={};for(int x=0;x<k;x++)for(int j=0;j<7;j++)cin>>W[x][j];if(k==0)continue;
  int mono=0,binar=0;for(int j=0;j<7;j++){int set=0;for(int x=0;x<k;x++)set|=1<<W[x][j];int z=__builtin_popcount(set);if(z==1)mono|=1<<j;if(z<=2)binar|=1<<j;}
  struct P{int mask,dist,weight,points;};vector<P>P;
  for(int x=0;x<k;x++)for(int y=0;y<=x;y++){int dm=0;for(int j=0;j<7;j++)if(W[x][j]!=W[y][j])dm|=1<<j;assert(__builtin_popcount(dm)==ds[x][y]);P.push_back({dm,ds[x][y],x==y?1:2,(1<<x)|(1<<y)});}
  for(auto [fm,bm]:masks){if((fm&mono)!=fm||(bm&binar)!=bm)continue;
   I choices=I(1)<<__builtin_popcount(bm&mono);I w=choices*amb;
   vector<const vector<int>*> feat;for(auto p:P){int d=__builtin_popcount(p.mask&bm);feat.push_back(&V[d][p.dist-d]);}
   for(int x=0;x<(int)P.size();x++)for(int y=0;y<(int)P.size();y++){
    if((P[x].points|P[y].points)!=(1<<k)-1)continue;I f=w*P[x].weight*P[y].weight;
    auto &u=*feat[x],&v=*feat[y];for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(u[i]&&v[j])acc(T[(size_t(id)*m+i)*m+j],Z(f)*u[i]*v[j]);
   }
  }
 }
 assert(count==nv);I mx=0;for(auto x:T)mx=max(mx,llabs(x));cerr<<"family "<<r<<" "<<b<<" forms "<<m<<" tensor max "<<mx<<"\n";ofstream f(argv[3],ios::binary);f.write((char*)&nv,4);f.write((char*)&m,4);f.write((char*)T.data(),T.size()*8);
}
