// Exact implicit synchronous product cycle test (no edge list for product).
// Topological sink pruning, retaining only vertices that can reach a cycle.
#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <numeric>
using namespace std;
using Graph=vector<array<vector<uint32_t>,3>>;
Graph readG(){uint32_t n;cin>>n;Graph G(n);for(uint32_t i=0;i<n;i++)for(int c=0;c<3;c++){int d;cin>>d;G[i][c].resize(d);for(auto &v:G[i][c])cin>>v;}return G;}
Graph rev(const Graph&G){Graph R(G.size());for(uint32_t u=0;u<G.size();u++)for(int c=0;c<3;c++)for(auto v:G[u][c])R[v][c].push_back(u);return R;}
int main(){
 auto A=readG(),B=readG(),RA=rev(A),RB=rev(B);uint64_t n=A.size(),m=B.size(),K=n*m;
 if(K>100000000){cerr<<"cap before allocation\n";return 3;}
 vector<uint16_t>deg(K);vector<uint32_t>q;q.reserve(K);uint64_t totalEdges=0;
 for(uint32_t a=0;a<n;a++)for(uint32_t b=0;b<m;b++){
  uint64_t d=0;for(int c=0;c<3;c++)d+=A[a][c].size()*B[b][c].size();
  assert(d<65536);uint32_t p=a*m+b;deg[p]=d;totalEdges+=d;if(!d)q.push_back(p);
 }
 cout<<"states "<<K<<" edges "<<totalEdges<<" initial_nonzero "<<K-q.size()<<endl;
 for(uint64_t i=0;i<q.size();i++){
  uint32_t p=q[i],a=p/m,b=p%m;
  for(int c=0;c<3;c++)for(auto u:RA[a][c])for(auto v:RB[b][c]){
   auto j=u*m+v;if(deg[j]&&!--deg[j])q.push_back(j);
  }
 }
 cout<<"pruned "<<q.size()<<" remaining "<<K-q.size()<<endl;
 if(q.size()==K)return 0;
 // each remaining node has a successor remaining. Find an exact cycle.
 uint32_t s=0;while(!deg[s])s++;
 vector<int32_t>where(K,-1);vector<uint32_t>path;string labels;
 while(where[s]<0){
  where[s]=path.size();path.push_back(s);uint32_t a=s/m,b=s%m;bool f=false;
  for(int c=0;c<3&&!f;c++)for(auto u:A[a][c]){for(auto v:B[b][c]){auto j=u*m+v;if(deg[j]){s=j;labels+=char('0'+c);f=true;break;}}if(f)break;}
  assert(f);
 }
 int i=where[s];cout<<"CYCLE "<<labels.substr(i)<<endl;
 for(;i<(int)path.size();i++)cout<<path[i]/m<<" "<<path[i]%m<<" "<<labels[i]<<"\n";
}
