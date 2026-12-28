#include "local8profile.cpp"
#include <iostream>
#include <map>
#include <chrono>
static bool le(const array<uint8_t,64>& a,const array<uint8_t,64>& b){for(int i=0;i<64;i++)if(a[i]>b[i])return false;return true;}
int main(int argc,char**argv){init_local8();int pat=atoi(argv[1]);int sb=1; // set shared S0 edges 45,46,56 all 1 (transitive)
unsigned s=0;for(int i=4;i<7;i++)for(int j=i+1;j<7;j++)s|=1u<<eid[i][j];for(int i=4;i<7;i++)if(pat>>(i-4)&1)s|=1u<<eid[i][7];
vector<int> rows; for(int r=0;r<16;r++)if((r&7)!=7)rows.push_back(r); // private vertex wins towards S0 if all 3 bits 1
vector<pair<array<uint8_t,64>,unsigned>>mins[9];
map<array<uint8_t,64>,long long> hist;long long ct=0;int base[9]={};
for(int a:rows)for(int b:rows)if(b>=a)for(int c:rows)if(c>=b)for(int d:rows)if(d>=c){
 int r[4]={a,b,c,d};unsigned m=s;for(int i=0;i<4;i++)for(int j=4;j<8;j++)if(r[i]>>(j-4)&1)m|=1u<<eid[i][j];
 for(int in=0;in<64;in++){unsigned n=m;int q=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(in>>q++&1)n|=1u<<eid[i][j];array<uint8_t,64>p;profile8(n,p.data());ct++;base[p[0]]++;auto &vmins=mins[p[0]];hist[p]++;bool dominated=false;for(auto& [v,x]:vmins)if(le(v,p)){dominated=true;break;}if(dominated)continue;erase_if(vmins,[&](auto &v){return le(p,v.first);});vmins.push_back({p,n});}
}
cerr<<"pattern "<<pat<<" count "<<ct<<" minprofiles "<<0<<" baseline ";for(int i=0;i<9;i++)cerr<<base[i]<<" ";cerr<<"\n";for(auto& [p,c]:hist){cerr<<c;for(auto x:p)cerr<<" "<<int(x);cerr<<"\n";}for(auto& ms:mins)for(auto&[p,n]:ms){cout<<n;for(auto x:p)cout<<" "<<int(x);cout<<"\n";}
}
