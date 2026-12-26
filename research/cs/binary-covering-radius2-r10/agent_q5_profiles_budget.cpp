#include <bits/stdc++.h>
using namespace std;int R,lo,hi,P[20],W[20],order[20],C[32];vector<pair<int,int>> pairs[32];long long nodes[20];map<vector<int>,long long>hist;int minbad=99999;vector<int>sol;long long ns=0;
void dfs(int k,int total){
 ++nodes[k];int rem=R-k;if(total+rem*lo>50||total+rem*hi<50)return;
 // optimistic capacity for unfinished quotient differences
 int missing=0;
 for(int g=1;g<32;g++){
  int sum=0,coef=0;bool freepair=false;for(auto [i,j]:pairs[g]){
   sum+=(W[i]?W[i]:lo)*(W[j]?W[j]:lo);
   if(!W[i]&&!W[j])freepair=true;else if(!W[i])coef=max(coef,W[j]);else if(!W[j])coef=max(coef,W[i]);
  }
  int E=50-total-rem*lo;
  int gain=E*coef;if(freepair)gain=max(gain,(E+2*lo)*(E+2*lo)/4-lo*lo);
  if(sum+gain<32)return;
 }
 if(k==R){
  int inside=0;for(int i=0;i<R;i++)inside+=W[i]*(W[i]-1)/2;if(inside<31)return;
  ++ns;vector<int> h(hi+1);for(int i=0;i<R;i++)++h[W[i]];hist[h]++;
  if(ns<=8){cout<<"weights ";for(int i=0;i<R;i++)cout<<W[i]<<",";cout<<endl;}return;
 }
 int i=order[k];for(int w=lo;w<=hi;w++){W[i]=w;dfs(k+1,total+w);}W[i]=0;
}
int main(int argc,char**argv){lo=atoi(argv[1]);hi=atoi(argv[2]);int x;while(cin>>x)P[R++]=x;assert(R>=10&&R<=16);for(int i=0;i<R;i++)for(int j=0;j<i;j++)pairs[P[i]^P[j]].push_back({i,j});int deg[20]={};for(int g=1;g<32;g++)for(auto [i,j]:pairs[g])deg[i]+=10/(int)pairs[g].size(),deg[j]+=10/(int)pairs[g].size();iota(order,order+R,0);sort(order,order+R,[&](int i,int j){return deg[i]>deg[j];});auto t=chrono::steady_clock::now();dfs(0,0);cout<<"feasible "<<ns<<" nodes ";for(int i=0;i<=R;i++)cout<<nodes[i]<<",";cout<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;for(auto&[h,n]:hist){for(int i=lo;i<=hi;i++)cout<<h[i]<<",";cout<<" count "<<n<<endl;}}
