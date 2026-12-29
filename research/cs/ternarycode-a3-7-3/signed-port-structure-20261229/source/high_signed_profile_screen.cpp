// Exact necessary local profile screen, not a global code feasibility test.
// Enumerate sorted pairs of port degrees (0<=a<=b<=6) for seven coordinates.
// Pair capacity inequality applies to every subset of signed ports;
// unused-pair graph is simple multipartite with even-degree deficits.
#include <bits/stdc++.h>
using namespace std;
using ll=long long;
vector<pair<int,int>> P;int a[7],b[7];ll hist[29][6]={};
using U=__uint128_t;U poss[29][15][8];
void check(int d){
 auto &h=hist[d];h[0]++;
 int M=accumulate(b,b+7,0);
 if(2*M>3*d+21)return;
 h[1]++;
 int ns=0;for(int i=0;i<7;i++)ns+=(a[i]==6)+(b[i]==6);
 for(int i=0;i<7;i++){int s=ns-(a[i]==6)-(b[i]==6);if(2*a[i]<s||2*b[i]<s)return;}
 h[2]++;
 // Exact max of sum of degrees for all subsets with k ports and p double
 // coordinates; choosing only the majority optimizes single-port picks.
 int dp[15][8],next[15][8];for(auto &r:dp)fill(begin(r),end(r),-1000);dp[0][0]=0;
 for(int i=0;i<7;i++){
  for(auto &r:next)fill(begin(r),end(r),-1000);
  for(int k=0;k<=2*i;k++)for(int q=0;q<=i;q++)if(dp[k][q]>=0){
   next[k][q]=max(next[k][q],dp[k][q]);
   next[k+1][q]=max(next[k+1][q],dp[k][q]+b[i]);
   next[k+2][q+1]=max(next[k+2][q+1],dp[k][q]+a[i]+b[i]);
  }
  memcpy(dp,next,sizeof dp);
 }
 for(int k=0;k<=14;k++)for(int q=0;q<=7;q++)if(dp[k][q]>=0){
  int cap=k*(k-1)/2-q,m=dp[k][q];
  if(m>d+cap||2*m>3*d+cap)return;
 }
 h[3]++;
 // Ordinary Erdos-Gallai deficits as an independent necessary condition.
 int v[14];for(int i=0;i<7;i++)v[2*i]=12-2*a[i],v[2*i+1]=12-2*b[i];
 sort(v,v+14,greater<int>());int left=0;
 for(int k=1;k<=14;k++){left+=v[k-1];int right=k*(k-1);for(int j=k;j<14;j++)right+=min(k,v[j]);if(left>right)return;}
 h[4]++;
 // Every subset/its complement has three independent pair budgets.
 // Enumerate possible triple counts by intersection size, then use DP
 // to test every attainable degree sum (including non-extreme ones).
 U D[15][8]={},Q[15][8]={};D[0][0]=1;
 for(int i=0;i<7;i++){
  memset(Q,0,sizeof Q);
  for(int k=0;k<=2*i;k++)for(int p=0;p<=i;p++)if(D[k][p]){
   U z=D[k][p];Q[k][p]|=z;Q[k+1][p]|=(z<<a[i])|(z<<b[i]);
   Q[k+2][p+1]|=z<<(a[i]+b[i]);
  }memcpy(D,Q,sizeof D);
 }
 for(int k=0;k<=14;k++)for(int p=0;p<=7;p++)if(D[k][p]&~poss[d][k][p])return;
 h[5]++;
}
void rec(int pos,int lo,int sum,int mx){
 if(pos==7){if(sum>=48&&sum%3==0&&mx>=8)check(sum/3);return;}
 for(int j=lo;j<int(P.size());j++){auto [x,y]=P[j];int n=x+y;a[pos]=x;b[pos]=y;rec(pos+1,j,sum+n,max(mx,n));}
}
int main(){
 for(int d=16;d<=28;d++)for(int k=0;k<=14;k++)for(int p=0;p<=7;p++){
  int singles=k-2*p,empty=7-p-singles;if(singles<0||empty<0)continue;
  int P=k*(k-1)/2-p,R=(14-k)*(13-k)/2-empty,X=k*(14-k)-singles;
  for(int t0=0;t0<=d;t0++)for(int t1=0;t1<=d-t0;t1++)for(int t2=0;t2<=d-t0-t1;t2++){
   int t3=d-t0-t1-t2;
   if(t2+3*t3<=P&&t1+3*t0<=R&&2*(t1+t2)<=X)poss[d][k][p]|=U(1)<<(t1+2*t2+3*t3);
  }
 }
 for(int a=0;a<=6;a++)for(int b=a;b<=6;b++)P.emplace_back(a,b);rec(0,0,0,0);ll t[6]={};
 cout<<"d raw majority saturated subset EG allpair\n";for(int d=16;d<=28;d++){cout<<d;for(int j=0;j<6;j++)cout<<" "<<hist[d][j],t[j]+=hist[d][j];cout<<"\n";}cout<<"total";for(auto x:t)cout<<" "<<x;cout<<"\n";}
