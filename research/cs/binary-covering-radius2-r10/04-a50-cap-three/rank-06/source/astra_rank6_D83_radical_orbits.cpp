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
int main(){rec({});assert(group.size()==20160);vector<int>g(group.size());for(int i=0;i<(int)g.size();i++)g[i]=i;
long long total=0,nonneg=0,capacity=0;auto A=reps(ALL,g);cerr<<"subset reps "<<A.size()<<"\n";
for(M a:A){auto ga=stab(a,g);auto B=reps(ALL^a,ga);for(M b:B){auto gb=stab(b,ga);M rem=ALL^a^b;for(M c:reps(rem,gb)){total++;array<int,16>y,n; y[0]=25;for(int j=1;j<16;j++)y[j]=(a>>(j-1)&1)?-7:(b>>(j-1)&1)?5:(c>>(j-1)&1)?-3:1;
bool ok=1;int sum=0;for(int j=0;j<16;j++){int z=0;for(int k=0;k<16;k++)z+= (__builtin_parity(j&k)?-1:1)*y[k];if(z<0||z%8){ok=0;break;}n[j]=z/8;sum+=n[j];}if(!ok)continue;assert(sum==50);nonneg++;
int intra=0;for(int x:n)intra+=x*(x-1)/2;if(intra<99||intra>189)continue;
for(int d=1;d<16;d++){int s=0;for(int j=0;j<16;j++)s+=n[j]*n[j^d];s/=2;if(s<64||s>192||s%2){ok=0;break;}}
if(!ok)continue;capacity++;
cout<<a<<" "<<b<<" "<<c<<" "<<intra;for(int x:n)cout<<" "<<x;cout<<"\n";
}}}
cerr<<"total orbit reps "<<total<<" valid occupancies "<<nonneg<<" valid pair capacities "<<capacity<<"\n";}
