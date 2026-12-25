// Topological-order-only causal upper bound over every complement pairing.
// No claim that bounds are attained; each chain is increasing in this order.
#include<bits/stdc++.h>
using namespace std;
int mate[14],v[14],sg[14];long long hist[141]{};long long pairs=0,term_survive=0;int best=0;
void rec(int used,int n){if(n==7){pairs++;int mx=0;for(int z=0;z<128;z++){int t[14],C[14],b[14];for(int i=0;i<14;i++)t[i]=sg[i]==(z>>v[i]&1);if(t[0])continue;int s=0;for(int i=13;i>=0;i--){s+=t[i];C[i]=s;}C[0]=0;for(int i=0;i<14;i++)b[i]=min(C[i],C[mate[i]]+t[i]);int total=0;for(int i=0;i<14;i++)if(i<mate[i]){int q=mate[i],sum=b[i]+b[q];if(q==i+1)sum=min(sum,C[i]);total+=sum;}mx=max(mx,total);term_survive+=total>=51;}hist[mx]++;if(mx>best){best=mx;cout<<"BEST "<<best<<" pairing";for(auto x:mate)cout<<" "<<x;cout<<endl;}return;}int a=0;while(used>>a&1)a++;for(int b=a+1;b<14;b++)if(!(used>>b&1)){mate[a]=b;mate[b]=a;v[a]=v[b]=n;sg[a]=0;sg[b]=1;rec(used|1<<a|1<<b,n+1);}}
int main(){rec(0,0);cout<<"pairings "<<pairs<<" histogram";long long cut=0;for(int i=0;i<141;i++)if(hist[i]){cout<<" "<<i<<":"<<hist[i];if(i<51)cut+=hist[i];}cout<<"\ncut "<<cut<<" term survivors "<<term_survive<<" best "<<best<<endl;}
