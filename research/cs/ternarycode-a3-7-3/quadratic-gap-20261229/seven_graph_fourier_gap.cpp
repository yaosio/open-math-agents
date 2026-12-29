// Exact lower bound on F6 for a nonzero offdiagonal graph: minimize
// independently over edge signs in each six-coordinate deletion, and over
// diagonal-sum residues c_i with sum c_i=0 mod3.  Relaxation of true signs.
#include<bits/stdc++.h>
using namespace std;int A[32768][3],E[7][7],mp[7][21];int D[7][1<<21];
int main(int ac,char**av){ifstream f(av[1]);for(int i=0;i<32768;i++){int k;f>>k>>A[i][0]>>A[i][1]>>A[i][2];assert(k==i);}int n=0;vector<pair<int,int>>G;for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){E[i][j]=n++;G.emplace_back(i,j);}for(int k=0;k<7;k++){int i=0;for(int j=0;j<21;j++){auto[a,b]=G[j];mp[k][j]=a==k||b==k?0:1<<i++;}assert(i==15);for(int m=1;m<1<<21;m++){int b=__builtin_ctz(m);D[k][m]=D[k][m&(m-1)]|mp[k][b];}}
 int best=9999,bm=0,bestby[22];fill(bestby,bestby+22,9999);long long hist[674]={};for(int m=1;m<1<<21;m++){int q[3]={0,999,999};for(int k=0;k<7;k++){int *v=A[D[k][m]],r[3]={999,999,999};for(int x=0;x<3;x++)for(int y=0;y<3;y++)r[(x+y)%3]=min(r[(x+y)%3],q[x]+v[y]);copy(r,r+3,q);}if(q[0]<best)best=q[0],bm=m;bestby[__builtin_popcount(m)]=min(bestby[__builtin_popcount(m)],q[0]);hist[q[0]]++;}
 cout<<"minimum nonscalar offdiag F6 cost "<<best<<" graph "<<bm<<"\n";for(int i=1;i<22;i++)cout<<i<<" "<<bestby[i]<<"\n";for(int i=0;i<674;i++)if(hist[i])cout<<"hist "<<i<<" "<<hist[i]<<"\n";}
