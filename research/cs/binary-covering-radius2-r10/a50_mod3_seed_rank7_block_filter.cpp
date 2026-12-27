#include<bits/stdc++.h>
using namespace std;int R[1024],g[1024];using Key=pair<uint64_t,uint64_t>;
int main(){for(int &x:R)cin>>x;for(int &x:g)cin>>x;int id,n,cv,M,ct,closed=0;map<int,int>hist;map<pair<int,int>,int>rankhist;
 while(cin>>id>>n>>cv>>M>>ct){int K[8];for(int &x:K)cin>>x;vector<int>xs(n);for(int &x:xs)cin>>x;vector<int>Q;for(int x=0;x<1024;x++){bool ok=true;for(int k:K)if(__builtin_parity((k&1023)&x)!=(k>>10)){ok=false;break;}if(ok)Q.push_back(x);}assert(Q.size()==128);
 // Pattern equality up to a common sign across all active mode characters.
 map<Key,array<int,3>>cost;
 for(int x:Q){Key z={0,0};int factor=1-2*__builtin_parity(xs[0]&x);for(int j=0;j<n;j++)if(__builtin_parity(xs[j]&x)^(factor<0)){if(j<64)z.first|=1ULL<<j;else z.second|=1ULL<<(j-64);}
  auto& c=cost[z];for(int d=0;d<3;d++)c[d]+=(R[x]+factor*d+3)%3;
 }
 int bound=0;for(auto[z,c]:cost)bound+=*min_element(c.begin(),c.end());
 if(bound>M){closed++;continue;}
 hist[n]++;rankhist[{n,cost.size()}]++;
 cout<<id<<" "<<n<<" "<<M<<" "<<bound<<" "<<cost.size();for(int k:K)cout<<" "<<k;for(int x:xs)cout<<" "<<x;cout<<"\n";
 }
 cerr<<"closed by block lower mass "<<closed<<"\n";for(auto [n,c]:hist)cerr<<n<<":"<<c<<" ";cerr<<endl;for(auto[x,c]:rankhist)if(x.first>=20)cerr<<"mode "<<x.first<<" blocks "<<x.second<<" count "<<c<<endl;
}
