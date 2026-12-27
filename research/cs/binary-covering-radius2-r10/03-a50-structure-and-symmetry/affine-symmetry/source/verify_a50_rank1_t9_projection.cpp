#include<bits/stdc++.h>
using namespace std;using V=vector<int>;using VS=vector<V>;
bool ok(const V&n){int m=n.size(),f=__builtin_ctz((unsigned)m),N=256/m;
 for(int a=0;a<m;a++){if(n[a]<0||n[a]>N)return false;int c=(9-f)*n[a];for(int j=0;j<f;j++)c+=n[a^(1<<j)];if(c<N)return false;}
 for(int q=0;q<m;q++){int D=__builtin_popcount(q);int missing=N-(q==0?1+(9-f)*(8-f)/2:D==1?9-f:D==2?1:0),cnt=0;
  if(!q){for(int v:n)cnt+=v*(v-1)/2;}else for(int a=0;a<m;a++)if(a<(a^q))cnt+=n[a]*n[a^q];if(cnt<2*missing)return false;
 }
 for(int q=1;q<m;q++){int D=abs(9-2*__builtin_popcount(q)),w=0;for(int a=0;a<m;a++)w+=(__builtin_popcount(q&a)&1)?-n[a]:n[a];if(abs(w)*D>32||abs(w)+2*D>16||(__builtin_popcount(q)==1&&w<0))return false;}
 return true;}
V margin(const V&n,int j){V p(n.size()/2);for(int a=0;a<(int)n.size();a++){int b=(a&((1<<j)-1))|((a>>(j+1))<<j);p[b]+=n[a];}return p;}
int main(){
 VS cur={{32}};
 for(int k=1;k<=4;k++){
  set<V>out;long long raw=0;int m=1<<(k-1);
  for(auto &h:cur){V n(2*m);function<void(int)> rec=[&](int a){if(a==m){raw++;if(ok(n))out.insert(n);return;}for(int x=0;x<=h[a];x++){n[a]=x;n[a+m]=h[a]-x;rec(a+1);}};rec(0);}
  cout<<"k "<<k<<" exhaustive raw "<<raw<<" valid "<<out.size()<<endl;cur=VS(out.begin(),out.end());
 }
 VS ref;V v(16);while(cin>>v[0]){for(int i=1;i<16;i++)cin>>v[i];ref.push_back(v);}sort(ref.begin(),ref.end());assert(ref==cur);
 set<V>tab(cur.begin(),cur.end());long long trials=0,matches=0,valid=0;
 for(auto &h:cur)for(auto&p:cur){
  // Independently choose only the first dropped-coordinate marginal;
  // enumerate all integer pair splits and directly check other three marginals.
  bool consistent=true;for(int j=0;j<8;j++)if(p[j]+p[j+8]!=h[2*j]+h[2*j+1])consistent=false;if(!consistent)continue;
  V n(32);function<void(int)>rec=[&](int j){
   if(j==8){trials++;for(int d=1;d<4;d++)if(!tab.count(margin(n,d)))return;matches++;if(ok(n))valid++;return;}
   int S=p[j];for(int a=max(0,S-h[2*j+1]);a<=min(S,h[2*j]);a++){int b=S-a;n[2*j]=a;n[2*j+1]=b;n[16+2*j]=h[2*j]-a;n[17+2*j]=h[2*j+1]-b;rec(j+1);}
  };rec(0);
 }
 assert(valid==0);cout<<"PASS exact four-dimensional profiles, fifth-dimension pair-split trials "<<trials<<" all-marginal matches "<<matches<<" valid "<<valid<<endl;
}
