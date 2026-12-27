// Exact integer replay of conditional 20-pair/3-single Gram projection bound.
#include <bits/stdc++.h>
using namespace std;using I=long long;using V=array<I,3>;using M=array<V,3>;
I dot(V a,V b){return a[0]*b[0]+a[1]*b[1]+a[2]*b[2];}I quad(const M&H,V a){return dot(a,{dot(H[0],a),dot(H[1],a),dot(H[2],a)});}
struct R{V v;I raw;};
int main(){int feasible=0,trace=0,grid=0;array<V,4> types={V{1,1,1},V{1,-1,1},V{1,1,-1},V{1,-1,-1}};for(int a=10;a<=18;a+=2)for(int b=a;b<=18;b+=2)for(int c=b;c<=18;c+=2){int n11=(a+b-c)/2,n10=a-n11,n01=b-n11,n00=21-n11-n10-n01;array<int,4> n={n00,n10,n01,n11};if(*min_element(n.begin(),n.end())<0)continue;feasible++;I x=21-2*a,y=21-2*b,z=21-2*c,det=21*21*21+2*x*y*z-21*(x*x+y*y+z*z);assert(det>0);M H={V{21,x,y},V{x,21,z},V{y,z,21}},adj={V{441-z*z,y*z-21*x,x*z-21*y},V{y*z-21*x,441-y*y,x*y-21*z},V{x*z-21*y,x*y-21*z,441-x*x}};
 vector<R> modes[4];I total=0,mn=LLONG_MAX;for(int i=0;i<4;i++){I best=0;for(int sign:{-1,1})for(int mask=0;mask<8;mask++){V r{};for(int j=0;j<3;j++)if(sign*types[i][j]<0)r[j]=mask>>j&1?2:-2;I val=quad(adj,r);modes[i].push_back({r,val});best=max(best,val);}total+=n[i]*best;if(n[i])mn=min(mn,best);}I num=total-mn;bool tr=5*num<69*det;trace+=tr;cout<<a<<","<<b<<","<<c<<" "<<num<<"/"<<det<<" traceExcluded="<<tr;
 if((a==12&&b==12&&c==16)||(a==10&&b==14&&c==16)){assert(num<15*det);I bestnum=0,bestden=1,checked=0;int N=256;for(int axis=0;axis<3;axis++)for(int j=-N;j<=N;j++)for(int k=-N;k<=N;k++){V v{};v[axis]=N;v[(axis+1)%3]=j;v[(axis+2)%3]=k;I hv=quad(H,v);assert(hv>0);I val=0,m=LLONG_MAX;for(int i=0;i<4;i++){I q=0;for(auto r:modes[i]){I s=dot(r.v,v);q=max(q,r.raw*hv-det*s*s);}val+=n[i]*q;if(n[i])m=min(m,q);}I nn=val-m,dd=det*hv;assert(2*nn<=27*dd);checked++;if((__int128)nn*bestden>(__int128)bestnum*dd){bestnum=nn;bestden=dd;}}
  assert(checked==3LL*513*513);grid++;cout<<" grid="<<checked<<" max="<<bestnum<<"/"<<bestden;
 }cout<<"\n";
}cout<<"feasible="<<feasible<<" trace="<<trace<<" grid="<<grid<<" survivors="<<feasible-trace-grid<<"\n";assert(feasible==20&&trace==11&&grid==2);}
