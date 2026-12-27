#include<bits/stdc++.h>
using namespace std;
int a[9],X[16],Y[16],n[16],C[16],sgn[16][16];
vector<int> dom[16];int order[15],p[16],lo[16][16],hi[16][16];
long long nodes,leaves,valid;bool stop;
void rec(int k){
 nodes++;if(stop)return;
 for(int j=0;j<16;j++){
  // layer counts 0..7 (10*n_i<=32+46) after normalized t=5 B projection
  int l=max(0,p[j]+lo[k][j]),h=min(496,p[j]+hi[k][j]);
  if(l>h||((l+15)/16)*16>h)return;
 }
 if(k==15){
  leaves++;int inv[16];copy(Y,Y+16,inv);for(int s=1;s<16;s*=2)for(int j=0;j<16;j+=2*s)for(int u=0;u<s;u++){int a=inv[j+u],b=inv[j+u+s];inv[j+u]=a+b;inv[j+u+s]=a-b;}for(int j=0;j<16;j++)assert(inv[j]==p[j]);int xorT=0;
  for(int j=0;j<16;j++){if(p[j]<0||p[j]%16)return;n[j]=p[j]/16;if(n[j]&1)xorT^=j;}
  if(xorT)return;
  for(int j=0;j<16;j++){int tot=0;for(int i=0;i<16;i++)tot+=C[i]*n[i^j];if(tot<32)return;}
  valid++;cout<<"KEEP ";for(int j=0;j<16;j++)cout<<n[j]<<",";cout<<endl;return;
 }
 int i=order[k];for(int y:dom[i]){Y[i]=y;
  for(int j=0;j<16;j++)p[j]+=sgn[i][j]*y;
  rec(k+1);
  for(int j=0;j<16;j++)p[j]-=sgn[i][j]*y;
 }
}
int main(){
 int id,v;while(cin>>id>>v){for(int &x:C)cin>>x;
  for(int i=0;i<16;i++)for(int j=0;j<16;j++)sgn[i][j]=__builtin_parity(i&j)?-1:1;
  for(int i=1;i<16;i++){
   X[i]=0;for(int j=0;j<16;j++)X[i]+=C[j]*sgn[i][j];dom[i].clear();
   for(int y=-13;y<=11;y+=4)if(abs(X[i])+abs(y)<=13)dom[i].push_back(y);
   order[i-1]=i;
  }
  sort(order,order+15,[](int i,int j){return dom[i].size()!=dom[j].size()?dom[i].size()<dom[j].size():i>j;});
  fill(lo[15],lo[15]+16,0);fill(hi[15],hi[15]+16,0);
  for(int k=14;k>=0;k--)for(int j=0;j<16;j++){int i=order[k],u=sgn[i][j]*dom[i].front(),v=sgn[i][j]*dom[i].back();lo[k][j]=lo[k+1][j]+min(u,v);hi[k][j]=hi[k+1][j]+max(u,v);}
  Y[0]=31;fill(p,p+16,31);nodes=leaves=valid=0;stop=false;auto t=chrono::steady_clock::now();rec(0);
  cout<<"PROFILE "<<id<<" label "<<v<<" nodes "<<nodes<<" inverse leaves "<<leaves<<" valid "<<valid<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
}
