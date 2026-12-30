// All abstract projection cell histograms for 27 cells of total size100.
// Exact high-count cap10 and conditional plane cost envelope. Output integer
// moments for convex hull separation. Necessary relaxation only.
#include<bits/stdc++.h>
using namespace std;
int E[9][11]={{},{},{},{},{12},{62},{62,63,65,68,72,77,78,80,83,87,92},{62,66,69,73,78,79,83,87,88,93,94},{62,71,75,89,94,97,101,106,107,109,112}};
int f(int t){return (t-3)*(t-4)/2;}
int c3(int t){return t<3?0:t*(t-1)*(t-2)/6;}int c4(int t){return t<4?0:t*(t-1)*(t-2)*(t-3)/24;}
uint64_t raw=0,pass=0;set<array<int,6>>V;int hist[9]={};
void dfs(int t,int n,int mass,int H,int k,int R,int J,int K,int F){
 if(mass<0||mass>8*n||mass<t*n||k>10)return;
 if(t==9){if(n||mass)return;raw++;if(H<4||R>E[H][k])return;pass++;hist[H]++;V.insert({R,J,K,F,R*R,k});return;}
 for(int z=0;z<=n;z++){
  if(z*t>mass)break;
  dfs(t+1,n-z,mass-z*t,z?t:H,k+(t>=6?z:0),R+z*f(t),J+z*c3(t),K+z*c4(t),F+z*f(t)*f(t));
 }
}
int main(){dfs(0,27,100,0,0,0,0,0,0);cerr<<"raw "<<raw<<" pass "<<pass<<" distinct moments "<<V.size()<<" byH";for(int z=4;z<=8;z++)cerr<<" "<<hist[z];cerr<<endl;for(auto&a:V){for(int j=0;j<6;j++)cout<<a[j]<<(j==5?'\n':' ');}}
