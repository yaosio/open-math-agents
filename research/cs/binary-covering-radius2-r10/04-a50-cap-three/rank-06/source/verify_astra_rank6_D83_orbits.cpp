#include <iostream>
#include <vector>
#include <array>
#include <fstream>
#include <set>
#include <algorithm>
#include <cstdint>
#include <cassert>
using namespace std;using Mask=uint16_t;const int F=32767;
struct Action{array<int,16> p; unsigned map(unsigned a)const{unsigned b=0;for(int j=1;j<=15;j++)if(a&(1<<(j-1)))b|=1<<(p[j]-1);return b;}};
vector<Action> G;
vector<int> invariant(int s,vector<int>const&g){vector<int>out;for(int i:g)if(G[i].map(s)==s)out.push_back(i);return out;}
vector<int> orbits(int domain,vector<int>const&g){vector<int>out;vector<uint8_t>seen(32768,0);for(int a=0;a<=domain;a=(a-domain)&domain){if(!seen[a]){out.push_back(a);for(int i:g)seen[G[i].map(a)]=1;}if(a==domain)break;}return out;}
array<int,3> canonical(int a,int b,int c){array<int,3> best{a,b,c};for(auto &g:G)best=min(best,array<int,3>{(int)g.map(a),(int)g.map(b),(int)g.map(c)});return best;}
bool eligible(int a,int b,int c){array<int,16>w,n;w[0]=50;for(int j=1;j<16;j++)w[j]=((a>>(j-1)&1)?-14:(b>>(j-1)&1)?10:(c>>(j-1)&1)?-6:2);
 // independent butterfly
 for(int s=1;s<16;s*=2)for(int i=0;i<16;i+=s*2)for(int j=i;j<i+s;j++){int x=w[j],y=w[j+s];w[j]=x+y;w[j+s]=x-y;}
 int sum=0,K=0;for(int i=0;i<16;i++){if(w[i]<0||w[i]%16)return false;n[i]=w[i]/16;sum+=n[i];K+=n[i]*(n[i]-1)/2;}assert(sum==50);
 if(K<99||K>189)return false;
 for(int d=1;d<16;d++){int t=0;for(int i=0;i<16;i++)if(i<(i^d))t+=n[i]*n[i^d];if(t<64||t>192||t%2)return false;}
 return true;}
int main(){
 for(int x=0;x<65536;x++){Action a;unsigned seen=0;for(int i=0;i<16;i++){int v=0;for(int j=0;j<4;j++)if(i>>j&1)v^=x>>(4*j)&15;a.p[i]=v;seen|=1<<v;}if(seen==65535)G.push_back(a);}
 assert(G.size()==20160);uint64_t sum=0;for(auto&a:G){int cyc=0;uint32_t seen=1;for(int x=1;x<16;x++)if(!(seen>>x&1)){cyc++;int y=x;do{seen|=1<<y;y=a.p[y];}while(y!=x);}sum+=1ull<<(2*cyc);}assert(sum%G.size()==0);uint64_t burnside=sum/G.size();
 vector<int>g;for(int i=0;i<(int)G.size();i++)g.push_back(i);set<array<int,3>> actual;long long count=0;
 for(int a:orbits(F,g)){auto ga=invariant(a,g);for(int b:orbits(F^a,ga)){auto gb=invariant(b,ga);for(int c:orbits(F^a^b,gb)){count++;if(eligible(a,b,c))assert(actual.insert(canonical(a,b,c)).second);}}}
 assert(count==burnside&&count==80104);
 ifstream f("astra-rank6-D83-radical.out");set<array<int,3>> given;int a,b,c,k,v;while(f>>a>>b>>c>>k){for(int j=0;j<16;j++)f>>v;assert(eligible(a,b,c));assert(given.insert(canonical(a,b,c)).second);}
 assert(actual==given&&given.size()==95);cout<<"PASS Burnside "<<burnside<<" color orbits, exact 95 eligible patterns\n";
}
