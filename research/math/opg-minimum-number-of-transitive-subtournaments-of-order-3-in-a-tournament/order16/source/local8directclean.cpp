// Direct orientation-by-orientation reference algorithm for local K8 profiles.
// Output order matches local8bitset.cpp. No minimum-profile search or other work.
#include "local8profile.cpp"
#include <fstream>
#include <iostream>
#include <map>
#include <string>
int main(int argc,char**argv){
 init_local8();int pat=atoi(argv[1]);unsigned shared=0;
 for(int i=4;i<7;i++)for(int j=i+1;j<7;j++)shared|=1u<<eid[i][j];
 for(int i=4;i<7;i++)if(pat>>(i-4)&1)shared|=1u<<eid[i][7];
 vector<int> rows;for(int r=0;r<16;r++)if((r&7)!=7)rows.push_back(r);
 map<array<uint8_t,64>,long long>hist;
 ofstream raw("tt3/results/local8-direct-"+to_string(pat)+".bin",ios::binary);
 for(int a:rows)for(int b:rows)if(b>=a)for(int c:rows)if(c>=b)for(int d:rows)if(d>=c){
  unsigned m=shared;int r[4]={a,b,c,d};
  for(int i=0;i<4;i++)for(int j=4;j<8;j++)if(r[i]>>(j-4)&1)m|=1u<<eid[i][j];
  for(int in=0;in<64;in++){
   unsigned n=m;int q=0;
   for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(in>>q++&1)n|=1u<<eid[i][j];
   array<uint8_t,64>p;profile8(n,p.data());hist[p]++;raw.write(reinterpret_cast<char*>(p.data()),64);
  }
 }
 for(auto&[p,n]:hist){cout<<n;for(auto x:p)cout<<" "<<int(x);cout<<"\n";}
}
