#include<bits/stdc++.h>
using namespace std;
struct P{int b,t,e,g;};vector<P> profiles;
bool solve(int b,int t,int e,bool inside){
 int B=18-b,T=31-t,E=46-e,M=16+e-b*t;
 if(min({B,T,E,M})<0||M>63)return false;
 vector<array<int,4>> d[2];
 for(auto p:profiles)if(p.b>=b&&p.t>=t&&p.e>=e){int x=p.b-b,y=p.t-t,z=p.e-e,m=x*y;if(x<=B&&y<=T&&z<=E&&m<=M)d[p.g].push_back({x,y,z,m});}
 if(d[0].empty()||(!inside&&d[1].empty()))return false;
 int N=(B+1)*(T+1)*(E+1);vector<uint64_t> src(N),dst(N);uint64_t mask=(1ull<<(M+1))-1;
 auto idx=[&](int x,int y,int z){return (x*(T+1)+y)*(E+1)+z;};
 if(inside)src[0]=1;else for(auto a:d[0])src[idx(a[0],a[1],a[2])]|=1ull<<a[3];
 auto &D=d[!inside];int n=inside?31:30;int l[4]={99,99,99,99},h[4]={0,0,0,0};
 for(auto a:D)for(int i=0;i<4;i++){l[i]=min(l[i],a[i]);h[i]=max(h[i],a[i]);}
 for(int k=1;k<=n;k++){
  fill(dst.begin(),dst.end(),0);int rem=n-k;
  for(int x=0;x<=B;x++)for(int y=0;y<=T;y++)for(int z=0;z<=E;z++){
   uint64_t v=src[idx(x,y,z)];if(!v)continue;
   for(auto a:D){
    int X=x+a[0],Y=y+a[1],Z=z+a[2];
    if(X+l[0]*rem>B||X+h[0]*rem<B||Y+l[1]*rem>T||Y+h[1]*rem<T||Z+l[2]*rem>E||Z+h[2]*rem<E)continue;
    int lo=max(0,M-h[3]*rem),hi=min(M,M-l[3]*rem);if(lo>hi)continue;
    uint64_t valid=((1ull<<(hi+1))-1)&~((1ull<<lo)-1);
    dst[idx(X,Y,Z)]|=(v<<a[3])&valid&mask;
   }
  }
  swap(src,dst);
 }
 return (src[idx(B,T,E)]>>M)&1;
}
int main(){int b,t,e,g;while(cin>>b>>t>>e>>g)profiles.push_back({b,t,e,g});int found=0;for(int e=26;e>=21;e--)for(int b=4;b<=14;b++)for(int t=4;t<=14;t++)for(int in=0;in<2;in++)if(solve(b,t,e,in)){cout<<"KEEP "<<e<<" "<<b<<" "<<t<<" "<<in<<endl;found++;}cout<<"total "<<found<<endl;}
