#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <set>
#include <cassert>
using namespace std;using M=uint16_t;const M ALL=32767;
struct G{array<M,15> p; M go(M a)const{M y=0;while(a){int i=__builtin_ctz(a);a&=a-1;y|=p[i];}return y;}};
vector<G> group;
void rec(vector<int> a){if(a.size()==4){G g;for(int i=1;i<16;i++){int z=0;for(int j=0;j<4;j++)if(i>>j&1)z^=a[j];g.p[i-1]=1<<(z-1);}group.push_back(g);return;}set<int>s={0};for(int v:a){auto b=s;for(int z:b)s.insert(z^v);}for(int i=1;i<16;i++)if(!s.count(i)){a.push_back(i);rec(a);a.pop_back();}}
vector<int> stab(M a,const vector<int>&gs){vector<int>r;for(int j:gs)if(group[j].go(a)==a)r.push_back(j);return r;}
vector<M> reps(M avail,const vector<int>&gs){vector<bool> seen(1<<15);vector<M>r;for(M x=avail;;x=(x-1)&avail){if(!seen[x]){r.push_back(x);for(int j:gs)seen[group[j].go(x)]=true;}if(!x)break;}return r;}

set<array<int,8>> H16,H24;
void makeH(){
 vector<int>P={};for(int x=0;x<64;x++)if((((x&3)==3)^((x>>2&3)==3)))P.push_back(x);assert(P.size()==24);
 for(int a=0;a<262144;a++){array<int,8>h{};for(int x:P){int y=0;for(int j=0;j<6;j++)if(x>>j&1)y^=a>>(3*j)&7;h[y]++;}
 for(int t=0;t<8;t++){array<int,8>z;for(int j=0;j<8;j++)z[j]=h[j^t];H24.insert(z);}}
 for(int a=0;a<4096;a++){array<int,8>h{};for(int x=0;x<16;x++){int y=0;for(int j=0;j<4;j++)if(x>>j&1)y^=a>>(3*j)&7;h[y]++;}
 for(int t=0;t<8;t++){array<int,8>z;for(int j=0;j<8;j++)z[j]=h[j^t];H16.insert(z);}}
 cerr<<"half projection histograms "<<H16.size()<<" "<<H24.size()<<"\n";
}
int main(){rec({});makeH();assert(group.size()==20160);vector<int>g(group.size());for(int i=0;i<(int)g.size();i++)g[i]=i;
long long total=0,nonneg=0,pass=0;auto A=reps(ALL,g);
for(M a:A){auto ga=stab(a,g);auto B=reps(ALL^a,ga);for(M b:B){auto gb=stab(b,ga);M rem=ALL^a^b;for(M c:reps(rem,gb)){total++;array<int,16>y,n; y[0]=3;for(int j=1;j<16;j++)y[j]=(a>>(j-1)&1)?3:(b>>(j-1)&1)?1:(c>>(j-1)&1)?0:-1;
bool ok=1;int sum=0;for(int j=0;j<16;j++){int z=0;for(int k=0;k<16;k++)z+= (__builtin_parity(j&k)?-1:1)*y[k];if(z<0||z%2){ok=0;break;}n[j]=z;sum+=n[j];}if(!ok)continue;assert(sum==48);nonneg++;
for(int h=1;h<16&&ok;h++){array<int,8>p0{},p1{};int j0=0,j1=0;for(int j=0;j<16;j++)if(__builtin_parity(h&j))p1[j1++]=n[j];else p0[j0++]=n[j];int a0=0,a1=0;for(int j=0;j<8;j++){a0+=p0[j];a1+=p1[j];}if(a0==16&&!H16.count(p0))ok=0;if(a1==16&&!H16.count(p1))ok=0;if(a0==24&&!H24.count(p0))ok=0;if(a1==24&&!H24.count(p1))ok=0;}
if(!ok)continue;pass++;cout<<a<<" "<<b<<" "<<c;for(int x:n)cout<<" "<<x;cout<<"\n";
}}}
cerr<<"total orbit reps "<<total<<" nonneg even "<<nonneg<<" surviving flat halves "<<pass<<"\n";}
