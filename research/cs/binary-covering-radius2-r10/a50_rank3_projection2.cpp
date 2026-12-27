#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using VS=vector<V>;int k,m,L;int pop[8],sg[16][16];vector<int> rem;long long raw,can,pass;
int maxLine(int a,int b,int c,int L){
 int p=a/2+b/2+c/2,r=(a&1)+(b&1)+(c&1);if(p>=L)return 4*L;
 int bins=L-p;if(bins>=r)return 4*p+2*r;
 if(bins==1)return 4*p+(r==2?3:4);
 assert(bins==2&&r==3);return 4*p+5;
}
bool verify(const V& n,int k){
 int m=1<<k,L=16/m;
 // all Walsh characters of projected H and Y, annihilating image U
 for(int q=1;q<m;q++){
  int w[8]={};for(int y=0;y<8;y++)for(int x=0;x<m;x++)w[y]+=(y?2:1)*n[y*m+x]*sg[q][x];
  for(int u=0;u<8;u++){int a=0;for(int y=0;y<8;y++)a+=sg[u][y]*w[y];if(abs(a)>16)return false;}
 }
 auto conv=[&](int a,int b,int q){int z=0;for(int x=0;x<m;x++)z+=n[a*m+x]*n[b*m+(x^q)];return z;};
 for(int h=0;h<m;h++){
  int total=0;
  for(int y=0;y<8;y++){int c=conv(y,y,h);if(!h)c-=pop[y];total+=(y?2:1)*c;}
  if(total/2+(h?0:count_if(pop+1,pop+8,[](int x){return x>0;}))<8*L-(h==0))return false;
  for(int z=1;z<8;z++){
   int c[3],j=0;for(int a=1;a<8;a++){int b=a^z;if(a<b)c[j++]=conv(a,b,h);}assert(j==3);
   int e=conv(0,z,h);
   if(maxLine(c[0],c[1],c[2],L)+e<4*L)return false;
  }
 }
 return true;
}
bool canon1(const V&n){for(int u=0;u<8;u++)for(int b=0;b<2;b++){for(int y=0;y<8;y++){int i=(sg[u][y]<0)^b;if(n[2*y+i]<n[2*y])return false;if(n[2*y+i]>n[2*y])break;}}return true;}
int main(){
 for(int i=0;i<16;i++)for(int j=0;j<16;j++)sg[i][j]=1-2*(__builtin_popcount(i&j)&1);
 int id;string tag;map<int,VS> all;while(cin>>tag>>id){assert(tag=="PROFILE");V n(16);for(int&x:n)cin>>x;all[id].push_back(n);}
 for(auto &[id,cur]:all){
  for(int y=0;y<8;y++)pop[y]=cur[0][2*y]+cur[0][2*y+1];
  set<V> out;long long nodes=0,full=0;
  for(int i=0;i<(int)cur.size();i++)for(int j=i;j<(int)cur.size();j++){
   V &a=cur[i],&b=cur[j];int lo[8],hi[8],order[8],p[8],remlo[9][8]={},remhi[9][8]={};V n(32);
   for(int y=0;y<8;y++){lo[y]=max(0,a[2*y]+b[2*y]-pop[y]);hi[y]=min(a[2*y],b[2*y]);order[y]=y;}
   sort(order,order+8,[&](int x,int y){return (hi[x]-lo[x])<(hi[y]-lo[y]);});
   for(int d=7;d>=0;d--){int y=order[d],x=(y?2:1)*(pop[y]-2*a[2*y]-2*b[2*y]+4*lo[y]),z=(y?2:1)*(pop[y]-2*a[2*y]-2*b[2*y]+4*hi[y]);
    for(int u=0;u<8;u++){int e=sg[u][y];remlo[d][u]=remlo[d+1][u]+min(e*x,e*z);remhi[d][u]=remhi[d+1][u]+max(e*x,e*z);}}
   int sum[8]={};
   function<void(int)> rec=[&](int d){nodes++;if(d==8){full++;if(verify(n,2)){
    out.insert(n);V z=n;for(int y=0;y<8;y++)swap(z[4*y+1],z[4*y+2]);out.insert(z);}
    return;}
    int y=order[d];for(int x=lo[y];x<=hi[y];x++){
     n[4*y]=x;n[4*y+1]=b[2*y]-x;n[4*y+2]=a[2*y]-x;n[4*y+3]=pop[y]-a[2*y]-b[2*y]+x;
     int v=(y?2:1)*(pop[y]-2*a[2*y]-2*b[2*y]+4*x);
     bool ok=true;for(int u=0;u<8;u++){sum[u]+=sg[u][y]*v;if(sum[u]+remlo[d+1][u]>16||sum[u]+remhi[d+1][u]<-16)ok=false;}
     if(ok)rec(d+1);for(int u=0;u<8;u++)sum[u]-=sg[u][y]*v;
    }
   };rec(0);
  }
  cerr<<"id "<<id<<" parent "<<cur.size()<<" nodes "<<nodes<<" full "<<full<<" pass "<<out.size()<<endl;
  for(auto&n:out){cout<<"PROFILE "<<id;for(int x:n)cout<<" "<<x;cout<<'\n';}
 }
}
