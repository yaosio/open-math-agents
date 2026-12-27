#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <cassert>
using namespace std;
int rank2(vector<uint32_t> a){int r=0; for(int i=0;i<32;i++){auto j=find_if(a.begin()+r,a.end(),[i](auto x){return (x>>i)&1;});if(j==a.end())continue;swap(a[r],*j);for(int k=r+1;k<(int)a.size();k++)if(a[k]>>i&1)a[k]^=a[r];r++;}return r;}
pair<int,int> ranks(const array<bool,256>& f){vector<int> pairs,triples;for(int i=0;i<256;i++){if(__builtin_popcount(i)==2)pairs.push_back(i);if(__builtin_popcount(i)==3)triples.push_back(i);}vector<uint32_t> r (8),t(28); // singleton by triple: transpose so only 8 bits per row
vector<uint32_t> rt(56);
for(int j=0;j<56;j++)for(int i=0;i<8;i++)if(!(triples[j]&(1<<i))&&f[triples[j]|1<<i])rt[j]|=1<<i;
for(int i=0;i<28;i++)for(int j=0;j<28;j++)if(!(pairs[i]&pairs[j])&&f[pairs[i]|pairs[j]])t[i]|=1u<<j;
return {rank2(rt),rank2(t)};}
int L(const array<bool,256>& f){auto [r,t]=ranks(f);return r==0?0:2*(1+r)+t;}
int main(){array<int,4>b={17,34,68,136};array<bool,256>Q{};for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)Q[b[i]|b[j]]=1;assert(L(Q)==46);
int minsum=100,mindual=100,mintau=100;map<array<int,4>,int>freq;map<array<int,4>,int>extra;
for(int a=0;a<65536;a++){array<bool,256>s{},z{},dual{};for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(a>>(4*i+j)&1){int n=(1<<i)|(1<<(4+j));for(int x:b)if(!(x&n))s[x|n]=!s[x|n];}
for(int x=0;x<256;x++){z[x]=Q[x]^s[x];dual[255^x]=z[x];}
auto [r,t]=ranks(s);int sum=L(s)+L(z),du=L(dual);if(a!=0&&a!=0x8421)minsum=min(minsum,sum);mindual=min(mindual,du);if(r==8)mintau=min(mintau,t);freq[{sum,du,r,t}]++;if(sum==60){vector<uint32_t> A(4),C(4);for(int j=0;j<4;j++){A[j]=(a>>(4*j))&15;C[j]=A[j]^(1<<j);}auto [r2,t2]=ranks(z);extra[{rank2(A)*2,rank2(C)*2,r2,t2}]++;}}
cout<<"minima "<<minsum<<" "<<mindual<<" "<<mintau<<"\n";assert(minsum==60&&mindual==30&&mintau==12);for(auto [k,c]:extra)cout<<"eq "<<k[0]<<" "<<k[1]<<" "<<k[2]<<" "<<k[3]<<": "<<c<<"\n";for(auto [k,c]:freq)cout<<k[0]<<" "<<k[1]<<" "<<k[2]<<" "<<k[3]<<": "<<c<<"\n";}
