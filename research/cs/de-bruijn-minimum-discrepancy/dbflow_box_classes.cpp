// Exact classification of width-three potential boxes on six symbols,
// normalized at a pure run. Quotient by relabeling AND changing anchor.
#include<bits/stdc++.h>
using namespace std;
int main(){
 constexpr int K=6,M=5;vector<pair<int,int>>p;for(int i=1;i<K;i++)for(int j=i+1;j<K;j++)p.push_back({i,j});
 vector<uint8_t>seen(1<<(2*p.size()));long long total=0,classes=0;
 int L[K][K]={};for(int j=1;j<K;j++){L[0][j]=0;L[j][0]=-3;}
 // t_ij=-L[j][i] after normalize counts at anchor.
 auto valid=[&](){for(int i=0;i<K;i++)for(int j=0;j<K;j++)for(int k=0;k<K;k++)
   if(i!=j&&j!=k&&i!=k&&L[i][j]+L[j][k]>L[i][k])return false;return true;};
 for(unsigned code=0;code<seen.size();code++){
  if(seen[code])continue;
  for(unsigned z=0;z<p.size();z++){auto[i,j]=p[z];int t=(code>>(2*z))&3;L[j][i]=-t;L[i][j]=t-3;}
  if(!valid()){seen[code]=1;continue;}
  // Any element may become anchor. Shift coordinates so all counts at
  // that symbol's pure run start are zero; differences transform by gauge.
  array<int,K>a; iota(a.begin(),a.end(),0);
  int ord=0;
  do {
   unsigned c=0;int z=a[0];
   for(unsigned b=0;b<p.size();b++){
    auto[i,j]=p[b];i=a[i];j=a[j];
    int t=-L[j][i]+L[z][i]-L[z][j];
    if(t<0||t>3){cerr<<"invalid gauge\n";return 1;}
    c|=unsigned(t)<<(2*b);
   }
   if(!seen[c])seen[c]=1,ord++;
  }while(next_permutation(a.begin(),a.end()));
  total+=ord;classes++;
  cout<<code<<" "<<ord<<"\n";
 }
 cerr<<"classes "<<classes<<" normalized metric boxes "<<total<<"\n";
}
