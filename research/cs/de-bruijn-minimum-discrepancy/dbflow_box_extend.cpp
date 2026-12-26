// Incremental exact metric-box classification, k -> k+1. Any normalized
// (k+1)-box restricts to a k-box; gauge and relabel before adding a vertex.
#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 int K=atoi(argv[1]),m=K-1; ifstream f(argv[2]);
 if(K<3||K>9)return 1;
 vector<pair<int,int>> old,p;
 for(int i=1;i<K;i++)for(int j=i+1;j<K;j++){p.push_back({i,j});if(j!=K-1)old.push_back({i,j});}
 vector<array<int,9>> perms;array<int,9> a{};iota(a.begin(),a.end(),0);
 do {perms.push_back(a);}while(next_permutation(a.begin(),a.begin()+K));
 unordered_set<uint64_t>seen;uint64_t code,ord;long long classes=0,tot=0,validext=0;
 int L[9][9]={};for(int j=1;j<K;j++)L[j][0]=-3;
 while(f>>code>>ord){
  for(int z=0;z<(int)old.size();z++){auto[i,j]=old[z];int t=(code>>(2*z))&3;L[j][i]=-t;L[i][j]=t-3;}
  for(unsigned add=0;add<(1u<<(2*(K-2)));add++){
   for(int i=1;i<K-1;i++){int t=(add>>(2*(i-1)))&3;L[K-1][i]=-t;L[i][K-1]=t-3;}
   bool valid=true;for(int i=0;i<K-1&&valid;i++)for(int j=0;j<K-1;j++)if(i!=j){
     int r=K-1;
     if(L[i][j]+L[j][r]>L[i][r]||L[i][r]+L[r][j]>L[i][j]||L[r][i]+L[i][j]>L[r][j]){valid=false;break;}
   }
   if(!valid)continue;validext++;
   uint64_t c0=0;for(unsigned b=0;b<p.size();b++){auto[i,j]=p[b];c0|=uint64_t(-L[j][i])<<(2*b);}
   if(seen.count(c0))continue;
   uint64_t cmin=UINT64_MAX;int cnt=0;
   for(const auto&a:perms){
    uint64_t c=0;int z=a[0];for(unsigned b=0;b<p.size();b++){auto[i,j]=p[b];i=a[i];j=a[j];int t=-L[j][i]+L[z][i]-L[z][j];if(t<0||t>3){cerr<<"gauge failure\n";return 2;}c|=uint64_t(t)<<(2*b);}
    cmin=min(cmin,c);cnt+=seen.insert(c).second;
   }
   classes++;tot+=cnt;cout<<cmin<<' '<<cnt<<'\n';
  }
 }
 cerr<<"K "<<K<<" classes "<<classes<<" normalized metric boxes "<<tot<<" valid extensions "<<validext<<'\n';
}
