// Exact maximum number of six-or-more fibers satisfying the verified
// connected-component three-color obstruction catalog. Translation of
// any selected prefix to 000 allows fixing vertex0 for this max.
#include<bits/stdc++.h>
using namespace std;using M=uint32_t;vector<M> by[27];int best=0;long long nodes=0;M winner=0;
void dfs(M set,M remain){
 nodes++;
 int n=__builtin_popcount(set);
 if(n>best){best=n;winner=set;cout<<"best "<<best<<" mask "<<winner<<" nodes "<<nodes<<endl;}
 while(remain&&n+__builtin_popcount(remain)>best){
  int v=__builtin_ctz(remain);M b=1u<<v;remain^=b;
  M next=set|b;bool ok=true;
  for(M f:by[v])if((next&f)==f){ok=false;break;}
  if(ok)dfs(next,remain);
 }
}
int main(){
 string l;int sets=0;while(getline(cin,l)){istringstream in(l);string t;in>>t;if(t!="bad")continue;int i;M s=0;while(in>>i)s|=1u<<i;sets++;for(int v=0;v<27;v++)if(s>>v&1)by[v].push_back(s);}
 assert(sets==2889);for(auto &v:by)sort(v.begin(),v.end(),[](M a,M b){int x=__builtin_popcount(a),y=__builtin_popcount(b);return x!=y?x<y:a<b;});
 dfs(1,((1u<<27)-1)^1);cout<<"EXACT max "<<best<<" nodes "<<nodes<<" witness "<<winner<<endl;
}
