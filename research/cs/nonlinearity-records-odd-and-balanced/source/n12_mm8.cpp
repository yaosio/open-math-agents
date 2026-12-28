#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <random>
#include <vector>
#include <set>
#include <cmath>
using namespace std;using U=uint64_t;
int main(){set<array<int,3>> plane;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++){array<int,3> t{a,b,a^b};sort(t.begin(),t.end());plane.insert(t);}vector<array<int,3>> p(plane.begin(),plane.end());vector<U> mask;for(auto t:p){U m=0;for(int u=0;u<64;u++)if(!__builtin_parity(u&t[0])&&!__builtin_parity(u&t[1]))m|=1ULL<<u;mask.push_back(m);}mt19937 rng(12345);array<int,8> a;int best=99;auto score=[&](){unsigned char counts[256]={}; unsigned char patterns[64]={};for(int j=0;j<8;j++){U m=mask[a[j]];while(m){int u=__builtin_ctzll(m);m&=m-1;patterns[u]|=1<<j;}}int s=0;for(int u=0;u<64;u++){int pat=patterns[u],k=__builtin_popcount(pat);if(k<=1)continue;if(k==3||k==7)s+=counts[pat]++>0;else s++;}return s;};for(int rep=0;rep<500;rep++){for(auto &v:a)v=rng()%p.size();int old=score();for(int step=0;step<10000;step++){int j=rng()%8,k=rng()%p.size(),tmp=a[j];a[j]=k;int sc=score();if(sc<=old || (rng()%1000)/1000.0<exp((old-sc)/(.15+1.8*(1.-step/10000.))))old=sc;else a[j]=tmp;if(old<best){best=old;printf("best %d, rep %d step %d planes",best,rep,step);for(auto i:a)printf(" (%d,%d,%d)",p[i][0],p[i][1],p[i][2]);puts("");fflush(stdout);}if(best<=8)return 0;}}}
