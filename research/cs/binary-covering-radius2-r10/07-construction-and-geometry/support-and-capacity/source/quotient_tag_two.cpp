#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
using Bits=array<U,8>;
int main(int ac,char**av){
 if(ac!=2)return 1;ifstream f(av[1]);vector<int>Q(50);for(auto &x:Q)f>>x;
 int r[512]{};for(int i=0;i<50;i++)for(int j=i+1;j<50;j++)r[Q[i]^Q[j]]++;
 set<vector<int>> sets;long long pairs=0,tests=0;
 auto start=chrono::steady_clock::now();
 for(int i=0;i<50;i++)for(int j=i+1;j<50;j++){
  int c[512]{},rr[512];copy(r,r+512,rr);vector<int>rem;
  for(int k=0;k<50;k++)if(k!=i&&k!=j){c[Q[k]]++;rem.push_back(Q[k]);rr[Q[i]^Q[k]]--;rr[Q[j]^Q[k]]--;}
  rr[Q[i]^Q[j]]--;
  Bits need{};vector<int>ds;for(int d=0;d<512;d++)if(rr[d]<(d?2:1)){need[d/64]|=U(1)<<(d%64);ds.push_back(d);}
  // For any d deficit, at least one new point must contribute an old-new pair,
  // or their mutual pair equals d. Reject candidates with >1 unfillable deficit.
  array<Bits,512>cov;
  for(int a=0;a<512;a++)if(c[a]<2){cov[a].fill(0);for(int d:ds)if(c[a^d])cov[a][d/64]|=U(1)<<(d%64);}
  for(int a=0;a<512;a++)if(c[a]<2){
   for(int b=a;b<512;b++)if(c[b]+(a==b)<2){
    if(min(Q[i],Q[j])==a&&max(Q[i],Q[j])==b)continue;
    int d=a^b;bool ok=true;
    for(int w=0;w<8;w++){U missing=need[w]&~(cov[a][w]|cov[b][w]);if(w==d/64)missing&=~(U(1)<<(d%64));if(missing){ok=false;break;}}
    if(!ok)continue;
    tests++;
    for(int t:ds)if(rr[t]+c[a^t]+c[b^t]+(d==t)<(t?2:1)){ok=false;break;}
    if(!ok)continue;
    vector<int>N=rem;N.push_back(a);N.push_back(b);sort(N.begin(),N.end());sets.insert(N);
   }
  }
  pairs++;
 }
 cerr<<"removal pairs "<<pairs<<" residual exact tests "<<tests<<" projected neighbors "<<sets.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 for(auto &s:sets){for(auto x:s)cout<<x<<" ";cout<<"\n";}
}
