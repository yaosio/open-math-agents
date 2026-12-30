// Exact scan near100 via ONE added word from all given 99 parents.
// Histogram and diverse lowest-E3 near-seed signatures; no inference
// of a real100 unless all conflicts absent, then verify directly.
#include<bits/stdc++.h>
using namespace std;unsigned pack[2187];int hd(int a,int b){unsigned x=pack[a]^pack[b];return __builtin_popcount((x|(x>>1))&0x5555);}
int main(){
 for(int i=0;i<2187;i++){int q=i;for(int j=0;j<7;j++)pack[i]|=(q%3)<<(2*j),q/=3;}
 int n;cin>>n;map<pair<int,int>,long long>hist;map<array<int,7>,pair<int,int>>best;vector<array<int,99>>P(n);
 for(auto&a:P)for(int&w:a)cin>>w;
 long long near=0;for(int i=0;i<n;i++){
  auto&A=P[i];bool in[2187]={};array<int,7>h={};for(int j=0;j<99;j++){in[A[j]]=true;for(int k=0;k<j;k++){int d=hd(A[j],A[k]);assert(d>=3);h[d-1]++;}}
  for(int x=0;x<2187;x++)if(!in[x]){
   int bad=0,bd=0;auto q=h;
   for(int a:A){int d=hd(a,x);q[d-1]++;if(d<3){bad++;bd=d;if(bad>1)break;}}
   if(bad>1)continue;
   if(!bad){ofstream o("/tmp/a373-near-addition-ANSWER.txt");for(int w:A)o<<w<<" ";o<<x<<"\n";cout<<"ACTUAL100 verified"<<endl;return 0;}
   near++;hist[{q[2],bd}]++;best.try_emplace(q,make_pair(i,x));
  }
 }
 vector<tuple<int,array<int,7>,int,int>>Q;for(auto[q,k]:best)Q.emplace_back(q[2],q,k.first,k.second);sort(Q.begin(),Q.end());ofstream o("/tmp/a373-near-addition-low-candidates.txt");
 for(int j=0;j<min<int>(100,Q.size());j++){auto[d,q,i,x]=Q[j];o<<d<<" ";for(int v:q)o<<v<<" ";o<<i<<" "<<x<<"\n";}
 cout<<"parents "<<n<<" near additions "<<near<<" distinct pair-histogram signatures "<<best.size()<<" min E3 "<<get<0>(Q.front())<<" max E3 "<<get<0>(Q.back())<<endl;for(auto[k,v]:hist)if(k.first<=810)cout<<k.first<<" "<<k.second<<" "<<v<<"\n";
}
