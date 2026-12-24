#define DFPN_LIBRARY
#include "dfpn_native.cpp"
int main(){
 load("oracle.bin");loadSym();loadUpper();loadBack();loadForward();
 int id,n,k,b;while(cin>>id>>n>>k>>b){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned v;cin>>v;p.a[i]=U(v);}p.transpose();
  auto masks=tightMasks(p,b);int count=0,raw=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!((p.a[i]|p.b[i])&bit(j))){raw++;if(masks[i]&bit(j))count++;}
  cout<<"CASE "<<id<<" raw "<<raw<<" allowed "<<count<<"\n";for(int i=0;i<n;i++)for(U z=masks[i];z;z&=z-1)cout<<id<<" "<<i<<" "<<low(z)<<"\n";
 }
}
