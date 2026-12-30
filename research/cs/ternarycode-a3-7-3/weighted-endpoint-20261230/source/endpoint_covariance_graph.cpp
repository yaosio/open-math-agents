// Exact charge feasibility on all ternary symmetric 7x7 covariance forms
// with specified diagonal multiplicities and F2..F7 upper budgets.
// Edges assigned exhaustively with triangle-charge lower-bound pruning.
// No graph symmetry assumption; each diagonal multiset is normalized by
// coordinate permutation only.
#include<bits/stdc++.h>
using namespace std;const int N=7;int E[N][N],Q[21],diagv[N],budget[8];vector<pair<int,int>>edges;int mod(int x){return (x%3+3)%3;}
struct T{int e[3],d;int m[4][4][4];};vector<T>tri;
int charge(int d,int x,int y,int z){int a=0;for(int b=1;b<=2;b++)for(int c=1;c<=2;c++)a+=mod(2*(d+2*(x*b+y*c+z*b*c)));return a;}
int lb(const T&t){return t.m[Q[t.e[0]]][Q[t.e[1]]][Q[t.e[2]]];}
long long nodes=0,leaves=0,ans=0;bool cap=false;chrono::steady_clock::time_point deadline;
int exactcharge(int k){
 int total=0;for(int mask=1;mask<128;mask++)if(__builtin_popcount((unsigned)mask)==k){
  vector<int>v;int d=0;for(int j=0;j<N;j++)if(mask>>j&1){v.push_back(j);d+=diagv[j];}
  for(int s=0;s<(1<<(k-1));s++){int q=d;for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){int x=a?(1+((s>>(a-1))&1)):1,y=b?(1+((s>>(b-1))&1)):1;q+=2*x*y*Q[E[v[a]][v[b]]];}total+=mod(2*q);}}
 return total;
}
void dfs(int n,int lower){
 nodes++;if(nodes%4096==0&&chrono::steady_clock::now()>deadline){cap=true;return;}
 if(lower>budget[3])return;
 if(n==21){leaves++;for(int k=2;k<=7;k++){int v=exactcharge(k);if(v>budget[k]||(budget[k]-v)%3)return;}ans++;if(ans<=10){cout<<"surviving Q ";for(int x:Q)cout<<x;cout<<" charges";for(int k=2;k<=7;k++)cout<<" "<<exactcharge(k);cout<<"\n";}return;}
 // Select unassigned edge in most near-tight triangles, and check min
 // total for each possible assignment; dynamic choice only reorders.
 int best=-1,bd=-1;for(int e=0;e<21;e++)if(Q[e]==3){int score=0;for(auto&t:tri)if(t.e[0]==e||t.e[1]==e||t.e[2]==e){int c=0;for(int j:t.e)c+=Q[j]!=3;score+=c*c+1;}if(score>bd)bd=score,best=e;}
 int e=best,old=0;vector<int>incident;for(int i=0;i<(int)tri.size();i++){auto&t=tri[i];if(t.e[0]==e||t.e[1]==e||t.e[2]==e){old+=lb(t);incident.push_back(i);}}
 for(int a=0;a<3;a++){Q[e]=a;int nw=lower-old;for(int j:incident)nw+=lb(tri[j]);if(nw<=budget[3])dfs(n+1,nw);Q[e]=3;if(cap)return;}
}
int main(int ac,char**av){
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){E[i][j]=E[j][i]=edges.size();edges.emplace_back(i,j);}
 // input diag counts c0,c1,c2 then F2,F3,F4,F5,F6,F7
 int id=0,c[3];for(int&i:c)cin>>i;assert(accumulate(c,c+3,0)==7);
 for(int v=0;v<3;v++)for(int j=0;j<c[v];j++)diagv[id++]=v;
 for(int k=2;k<=7;k++)cin>>budget[k];
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
  T t={{E[a][b],E[a][c],E[b][c]},diagv[a]+diagv[b]+diagv[c],{}};
  for(int i=0;i<4;i++)for(int j=0;j<4;j++)for(int k=0;k<4;k++){int m=100;for(int x=0;x<3;x++)if(i==3||i==x)for(int y=0;y<3;y++)if(j==3||j==y)for(int z=0;z<3;z++)if(k==3||k==z)m=min(m,charge(t.d,x,y,z));t.m[i][j][k]=m;}tri.push_back(t);
 }
 fill(Q,Q+21,3);int lower=0;for(auto&t:tri)lower+=lb(t);
 deadline=chrono::steady_clock::now()+chrono::seconds(ac>1?atoi(av[1]):60);dfs(0,lower);
 cout<<"nodes "<<nodes<<" leaves "<<leaves<<" surviving "<<ans<<" cap "<<cap<<"\n";
}
