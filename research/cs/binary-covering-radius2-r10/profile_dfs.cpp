#include<bits/stdc++.h>
using namespace std; using ll=long long;
int n,M,a[16],pos[16],cap=10000000; vector<pair<int,int>>P[16],edges;vector<array<int,16>>perms;ll nodes=0,leaves=0;bool stopped=false;chrono::steady_clock::time_point st;ofstream out;
int bestprod(int a,int b,int r){int tot=a+b+r,x=max(a,min(tot/2,tot-b));return x*(tot-x);}
void dfs(int k,int rem){if(++nodes>cap){stopped=true;return;}if(k==n){if(rem)return;leaves++;for(int i=0;i<n;i++)out<<pos[i]<<(i+1==n?'\n':' ');return;}
 int lo=1;for(auto [a,b]:edges){if(a==k&&pos[b])lo=max(lo,(64+pos[b]-1)/pos[b]);if(b==k&&pos[a])lo=max(lo,(64+pos[a]-1)/pos[a]);}
 for(int x=lo;x<=rem-(n-k-1);x++){
  pos[k]=x;bool ok=true;
  // exact partial lex leader: compare first determined difference, stop at unknown.
  for(const auto &p:perms){for(int i=0;i<=k;i++){if(p[i]>k)break;if(pos[i]<pos[p[i]])break;if(pos[i]>pos[p[i]]){ok=false;break;}}if(!ok)break;}
  if(!ok)continue;
  int lb[16];for(int i=0;i<n;i++)lb[i]=i<=k?pos[i]:1;
  for(auto [a,b]:edges){if(a>k&&b<=k)lb[a]=max(lb[a],(64+pos[b]-1)/pos[b]);if(b>k&&a<=k)lb[b]=max(lb[b],(64+pos[a]-1)/pos[a]);}
  int r=rem-x;for(int i=k+1;i<n;i++)r-=lb[i];if(r<0)continue;
  int used=0,extra=0;for(auto [a,b]:edges)if(a>k&&b>k&&!(used>>a&1)&&!(used>>b&1)){extra+=max(0,16-lb[a]-lb[b]);used|=(1<<a)|(1<<b);}if(extra>r)continue;
  // vertical capacity upper by convexity: place slack at largest unassigned fiber.
  int v=0,best=0;for(int i=0;i<n;i++){v+=lb[i]*(lb[i]-1)/2;if(i>k)best=max(best,lb[i]);}if(v+(r?best*r+r*(r-1)/2:0)<63)continue;
  for(int d=1;d<16;d++){int base=0,bonus=0;for(auto [a,b]:P[d]){int x=lb[a],y=lb[b];base+=x*y;if(a>k&&b>k)bonus=max(bonus,bestprod(x,y,r)-x*y);else if(a>k)bonus=max(bonus,r*y);else if(b>k)bonus=max(bonus,r*x);}if(base+bonus<64){ok=false;break;}}
  if(ok)dfs(k+1,rem-x);if(stopped)break;
 }
 pos[k]=0;
}
int main(int argc,char**argv){if(argc<2)return 1;ifstream f(argv[1]);f>>n>>M;for(int i=0;i<n;i++)f>>a[i];for(int j=0;j<M;j++){array<int,16>p{};for(int i=0;i<n;i++)f>>p[i];bool same=true;for(int i=0;i<n;i++)same&=p[i]==i;if(!same)perms.push_back(p);}for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)P[a[i]^a[j]].push_back({i,j});for(int d=1;d<16;d++){if(P[d].empty()){cout<<argv[1]<<" impossible no difference\n";return 0;}if(P[d].size()==1)edges.push_back(P[d][0]);}if(argc>2)cap=atoi(argv[2]);out.open(string(argv[1])+".profiles");st=chrono::steady_clock::now();dfs(0,50);cout<<argv[1]<<" uniqueEdges "<<edges.size()<<" nodes "<<nodes<<" canonicalProfiles "<<leaves<<" capped "<<stopped<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
