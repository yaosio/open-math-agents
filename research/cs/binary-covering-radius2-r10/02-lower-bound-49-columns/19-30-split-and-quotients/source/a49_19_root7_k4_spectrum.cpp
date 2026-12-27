#include<bits/stdc++.h>
using namespace std;
int X[16],Y[16],C[16],S[16][16],p[16],q[16],n[16],order[15],lo[16][16],hi[16][16],lq[16][16],hq[16][16],cent;
vector<int>D[16];
long long nodes,leaves,valid;
void rec(int d){
 nodes++;
 for(int j=0;j<16;j++){
  int l=max(0,p[j]+lo[d][j]),h=min(192,p[j]+hi[d][j]);
  if(l>h||((l+15)/16)*16>h||q[j]+hq[d][j]<512||q[j]+lq[d][j]>1440)return;
 }
 if(d==15){
  leaves++;
  int x=0;for(int j=0;j<16;j++){assert(p[j]>=0&&p[j]%16==0);n[j]=p[j]/16;if(n[j]&1)x^=j;}
  assert(x==cent);
  for(int j=0;j<16;j++){int c=0;for(int i=0;i<16;i++)c+=C[i]*n[i^j];assert(c*16==q[j]&&c>=32);}
  valid++;cout<<"KEEP ";for(int j=0;j<16;j++)cout<<n[j]<<",";cout<<"\n";return;
 }
 int u=order[d];for(int y:D[u]){
  Y[u]=y;
  for(int j=0;j<16;j++){int v=S[u][j]*y;p[j]+=v;q[j]+=v*X[u];}
  rec(d+1);
  for(int j=0;j<16;j++){int v=S[u][j]*y;p[j]-=v;q[j]-=v*X[u];}
 }
}
int main(){
 int id;
 for(int u=0;u<16;u++)for(int j=0;j<16;j++)S[u][j]=__builtin_parity(u&j)?-1:1;
 while(cin>>id>>cent){for(int&v:C)cin>>v;
  for(int u=1;u<16;u++){X[u]=0;for(int j=0;j<16;j++)X[u]+=C[j]*S[u][j];D[u].clear();
   for(int y=-10;y<=10;y+=2)if((y-(30-2*__builtin_parity(u&cent)))%4==0&&abs(y)+abs(X[u])<=11)D[u].push_back(y);
   order[u-1]=u;
  }
  sort(order,order+15,[](int a,int b){return D[a].size()!=D[b].size()?D[a].size()<D[b].size():abs(X[a])>abs(X[b]);});
  auto t=chrono::steady_clock::now();nodes=leaves=valid=0;
  if(!D[order[0]].empty()){
   for(int j=0;j<16;j++)lo[15][j]=hi[15][j]=lq[15][j]=hq[15][j]=0;
   for(int d=14;d>=0;d--)for(int j=0;j<16;j++){int u=order[d],a=S[u][j]*D[u].front(),b=S[u][j]*D[u].back();
    lo[d][j]=lo[d+1][j]+min(a,b);hi[d][j]=hi[d+1][j]+max(a,b);lq[d][j]=lq[d+1][j]+min(a*X[u],b*X[u]);hq[d][j]=hq[d+1][j]+max(a*X[u],b*X[u]);
   }
   fill(p,p+16,30);fill(q,q+16,570);rec(0);
  }
  cout<<"PROFILE "<<id<<" cent "<<cent<<" nodes "<<nodes<<" inverse leaves "<<leaves<<" valid "<<valid<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
}
