// Independently verify seven-graph charge bound on isomorphism classes,
// enumerating all 3^6 omission residues with seventh forced by sum=0.
#include<bits/stdc++.h>
using namespace std;int B[7][7],pr[1<<21],T[32768][3];vector<pair<int,int>>E;
int find(int x){return x==pr[x]?x:pr[x]=find(pr[x]);}
int main(int ac,char**av){ifstream f(av[1]);for(int m=0;m<32768;m++){int a;f>>a>>T[m][0]>>T[m][1]>>T[m][2];assert(a==m);}for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){B[i][j]=B[j][i]=E.size();E.emplace_back(i,j);}iota(pr,pr+(1<<21),0);
 // Precompute all masks for the six adjacent transpositions.
 vector<int>z(1<<21);for(int k=0;k<6;k++){int p[21];for(int j=0;j<21;j++){auto[a,b]=E[j];auto s=[&](int v){return v==k?k+1:v==k+1?k:v;};p[j]=1<<B[s(a)][s(b)];}for(int m=1;m<1<<21;m++){z[m]=z[m&(m-1)]|p[__builtin_ctz(m)];int a=find(m),b=find(z[m]);if(a!=b)pr[max(a,b)]=min(a,b);}}
 int reps=0,mn=999;for(int m=1;m<1<<21;m++)if(find(m)==m){reps++;int d[7]={};for(int k=0;k<7;k++){int t=0;for(int j=0;j<21;j++){auto[a,b]=E[j];if(a==k||b==k)continue;if(m>>j&1)d[k]|=1<<t;t++;}assert(t==15);}for(int code=0;code<729;code++){int s=0,cost=0,q=code;for(int k=0;k<6;k++){int a=q%3;q/=3;s+=a;cost+=T[d[k]][a];}cost+=T[d[6]][(3-s%3)%3];mn=min(mn,cost);}}
 cout<<"verified "<<reps<<" nonempty seven-vertex graph classes; minimum "<<mn<<"\n";assert(reps==1043&&mn==78);}
