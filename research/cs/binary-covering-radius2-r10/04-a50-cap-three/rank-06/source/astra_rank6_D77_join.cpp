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

#include <fstream>
#include <map>
int main(){rec({});set<array<int,16>>P;ifstream f("astra-rank6-D77-Pquotient.out");int a,b,c;array<int,16>n;while(f>>a>>b>>c){for(int&v:n)f>>v;int nz=count_if(n.begin(),n.end(),[](int v){return v>0;});if(nz==1)continue; // single U-coset impossible weight48
if(nz==2&&n[0]==32)continue; // cross 16 rank2, other rank6 weight32 impossible
for(auto&g:group){array<int,16>np{};for(int h=1;h<16;h++){// quotient dual action is inverse transpose; all GL actions same set, origin fixed
 int p=__builtin_ctz(g.p[h-1])+1;np[p]=n[h];}np[0]=n[0];P.insert(np);}}
cerr<<"distinct P images "<<P.size()<<"\n";vector<array<int,16>>p(P.begin(),P.end());int size=(p.size()+63)/64;
vector<vector<vector<uint64_t>>>B(16,vector<vector<uint64_t>>(65,vector<uint64_t>(size)));
for(int j=0;j<(int)p.size();j++)for(int i=0;i<16;i++)for(int v=p[j][i];v<=64;v++)B[i][v][j/64]|=1ull<<(j%64);
ifstream A("astra-rank6-D77-Aquotient.out");int intra;long long total=0,pairs=0,live=0;while(A>>a>>b>>c>>intra){for(int&v:n)A>>v;array<int,16>caps;int e=intra-63;caps[0]=min(e,126-e);if(e%2)continue;bool ok=1;for(int d=1;d<16;d++){int s=0;for(int j=0;j<16;j++)s+=n[j]*n[j^d];s/=2;e=s-64;if(e%2){ok=0;break;}caps[d]=min(e,128-e);}if(!ok)continue;total++;
vector<uint64_t>bits(size,~0ull);for(int i=0;i<16;i++)for(int j=0;j<size;j++)bits[j]&=B[i][caps[i]][j];int count=0;for(auto b:bits)count+=__builtin_popcountll(b);if(count){live++;pairs+=count;cout<<a<<" "<<b<<" "<<c<<" "<<count;for(int x:n)cout<<" "<<x;cout<<"\n";}}
cerr<<"A profiles "<<total<<" A with P feasible "<<live<<" total pairings "<<pairs<<"\n";}
