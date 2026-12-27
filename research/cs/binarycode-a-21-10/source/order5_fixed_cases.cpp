#include <bits/stdc++.h>
using namespace std;unsigned r5(unsigned a){return ((a<<1)&31)|(a>>4);}unsigned rot(unsigned w){unsigned r=0;for(int q=0;q<20;q+=5)r|=r5(w>>q&31)<<q;return r;}
unsigned fixed(int f){unsigned r=0;for(int j=0;j<4;j++)if(f>>j&1)r|=31<<(5*j);return r;}
unsigned norm(unsigned w){unsigned r=0;for(int q=0;q<20;q+=5){unsigned a=w>>q&31,m=a;for(int j=0;j<4;j++){a=r5(a);m=min(m,a);}r|=m<<q;}return r;}
bool edge(unsigned x,unsigned y){for(int i=0;i<5;i++){if(__builtin_popcount(x^y)<9)return false;y=rot(y);}return true;}
int main(){ifstream f("/tmp/a21-order5-orbits.txt");unsigned w;vector<unsigned>o;while(f>>w)o.push_back(w);map<array<int,3>,array<int,3>>cases;
for(int a=0;a<16;a++)for(int b=a+1;b<16;b++)for(int c=b+1;c<16;c++){array<int,3>d={__builtin_popcount(a^b),__builtin_popcount(a^c),__builtin_popcount(b^c)};sort(d.begin(),d.end());if(d[0]>=2)cases.try_emplace(d,array<int,3>{a,b,c});}
for(auto[d,F]:cases){vector<unsigned>v,reps;for(auto w:o){bool ok=true;for(int f:F)if(__builtin_popcount(w^fixed(f))<9)ok=false;if(!ok)continue;v.push_back(w);if(w==norm(w))reps.push_back(w);}long long sum=0,mi=1e9,ma=0;for(auto x:reps){long long z=0;for(auto y:v)z+=edge(x,y);sum+=z;mi=min(mi,z);ma=max(ma,z);}cout<<"type "<<d[0]<<d[1]<<d[2]<<" fixed="<<F[0]<<","<<F[1]<<","<<F[2]<<" candidateOrbits="<<v.size()<<" firstRepresentatives="<<reps.size()<<" compatible range="<<mi<<".."<<ma<<" mean="<<(double)sum/reps.size()<<"\n"<<flush;}
}
