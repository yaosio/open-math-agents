#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <random>
#include <vector>
#include <set>
#include <cmath>
using namespace std;using U=uint64_t;
int main(){set<array<int,3>> plane;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++){array<int,3> t{a,b,a^b};sort(t.begin(),t.end());plane.insert(t);}vector<array<int,3>> p(plane.begin(),plane.end());vector<U> mask;for(auto t:p){U m=0;for(int u=0;u<64;u++)if(!__builtin_parity(u&t[0])&&!__builtin_parity(u&t[1]))m|=1ULL<<u;mask.push_back(m);}mt19937 rng(12345);array<int,8> a;int best=99;auto score=[&](){unsigned char counts[256]={}; unsigned char patterns[64]={};for(int j=0;j<8;j++){U m=mask[a[j]];while(m){int u=__builtin_ctzll(m);m&=m-1;patterns[u]|=1<<j;}}int s=0;for(int u=0;u<64;u++){int pat=patterns[u],k=__builtin_popcount(pat);if(k<=1)continue;if(k==3||k==7)s+=counts[pat]++>0;else s++;}return s;};array<array<int,3>,8> start{{{1,60,61},{31,32,63},{1,52,53},{27,42,49},{23,45,58},{27,34,57},{13,50,63},{5,40,45}}};for(int j=0;j<8;j++)a[j]=lower_bound(p.begin(),p.end(),start[j])-p.begin();printf("start %d\n",score());auto base=a;for(int i=0;i<8;i++)for(int j=i+1;j<8;j++){a=base;for(int x=0;x<(int)p.size();x++){a[i]=x;for(int y=0;y<(int)p.size();y++){a[j]=y;int sc=score();if(sc<9){printf("best %d planes",sc);for(auto k:a)printf(" (%d,%d,%d)",p[k][0],p[k][1],p[k][2]);puts("");return 0;}}}}puts("no <=8 within two replacements");}