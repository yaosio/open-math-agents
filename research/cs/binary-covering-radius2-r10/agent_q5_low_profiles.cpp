#include <bits/stdc++.h>
using namespace std;using U=uint32_t;int R,Q[24],K,C,rep;struct Gr{int r;U ep;vector<U>P;};vector<Gr> G;long long all=0,pass=0;int best=999;
void dfs(int k,int start,U m){
 if(k==K){++all;for(auto&g:G){int s=9*g.r-3*__builtin_popcount(g.ep&m);if(g.r*9-s>0)for(U p:g.P)if((p&m)==p)s++;if(s<32)return;}++pass;cout<<rep<<" ";for(int i=0;i<R;i++)cout<<Q[i]<<" ";for(int i=0;i<R;i++)if(m>>i&1u)cout<<Q[i]<<" ";cout<<endl;return;}
 for(int i=start;i<=R-(K-k);i++){U x=m|1u<<i;bool ok=true;for(auto&g:G)if(g.r==4&&__builtin_popcount(g.ep&x)>1){ok=false;break;}if(ok)dfs(k+1,i+1,x);}
}
int main(int argc,char**argv){R=atoi(argv[1]);K=3*R-50;int x;while(cin>>rep){fill(Q,Q+R,0);for(int i=0;i<R;i++)cin>>Q[i];G.clear();for(int g=1;g<32;g++){Gr b{};for(int i=0;i<R;i++)for(int j=0;j<i;j++)if((Q[i]^Q[j])==g){b.P.push_back(1u<<i|1u<<j);b.ep|=1u<<i|1u<<j;}b.r=b.P.size();assert(b.r>=4);G.push_back(move(b));}sort(G.begin(),G.end(),[](auto&a,auto&b){return a.r<b.r;});all=pass=0;dfs(0,0,0);cerr<<"rep "<<rep<<" leaves "<<all<<" pass "<<pass<<endl;}}
