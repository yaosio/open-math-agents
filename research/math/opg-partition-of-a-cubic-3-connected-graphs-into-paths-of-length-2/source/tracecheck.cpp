// Independent exact Hamiltonian path nonexistence test for the nine graphs.
// Search states are endpoint + remaining mask; failed states are memoized.
#include <iostream>
#include <array>
#include <unordered_set>
#include <vector>
#include <cstdint>
#include <algorithm>
using namespace std;using U=uint32_t;using W=uint64_t;
array<U,30>a;unordered_set<W>bad;long long nodes;
bool dfs(int v,U m){
 ++nodes;if(!m)return true;W key=(W(m)<<5)|v;if(bad.count(key))return false;
 U avail=m|(U(1)<<v),t=m,choices=a[v]&m;int leaves=0;
 if(!choices){bad.insert(key);return false;}
 while(t){int x=__builtin_ctz(t);t&=t-1;int d=__builtin_popcount(a[x]&avail);if(!d|| (d==1&&++leaves>1)){bad.insert(key);return false;}}
 U seen=U(1)<<v,front=seen;
 while(front){int x=__builtin_ctz(front);front&=front-1;U z=a[x]&avail&~seen;seen|=z;front|=z;}
 if(seen!=avail){bad.insert(key);return false;}
 vector<int>c;while(choices){int x=__builtin_ctz(choices);choices&=choices-1;c.push_back(x);}
 sort(c.begin(),c.end(),[&](int x,int y){return __builtin_popcount(a[x]&m)<__builtin_popcount(a[y]&m);});
 for(int x:c)if(dfs(x,m^(U(1)<<x)))return true;
 bad.insert(key);return false;
}
int main(){string s;int graph=0;while(cin>>s){
 if(s.size()!=74||s[0]-63!=30)return 1;a.fill(0);bad.clear();nodes=0;
 int z=0;for(int i=0;i<30;i++)for(int j=0;j<i;j++){if(((s[1+z/6]-63)>>(5-z%6))&1){a[i]|=U(1)<<j;a[j]|=U(1)<<i;}z++;}
 bool yes=false;for(int v=0;v<30;v++)if(dfs(v,((U(1)<<30)-1)^(U(1)<<v))){yes=true;break;}
 cout<<++graph<<" traceable "<<yes<<" calls "<<nodes<<" failed states "<<bad.size()<<endl;if(yes)return 2;
}}
