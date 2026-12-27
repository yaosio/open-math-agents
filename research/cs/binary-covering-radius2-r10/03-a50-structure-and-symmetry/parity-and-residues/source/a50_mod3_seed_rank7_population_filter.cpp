#include<bits/stdc++.h>
using namespace std;int R[1024],g[1024];vector<array<int,8>> P[128];
int main(int argc,char**argv){ifstream p(argv[1]);int k;while(p>>k){array<int,8>m;for(int &x:m)p>>x;P[k].push_back(m);}for(int &x:R)cin>>x;for(int &x:g)cin>>x;
 int id,n,cv,closed=0;map<pair<int,int>,long long>hist;map<int,int>maxmass;while(cin>>id>>n>>cv){int K[8];for(int &x:K)cin>>x;vector<int>xs(n);for(int &x:xs)cin>>x;
 vector<int>basis,S={0};int L=0;for(int y:K){int u=y&1023;if(find(S.begin(),S.end(),u)!=S.end())continue;int h=S.size();for(int i=0;i<h;i++)S.push_back(S[i]^u);L|=(y>>10)<<basis.size();basis.push_back(u);}assert(S.size()==8);
 int pat=0;for(int i=1;i<8;i++)if(g[S[i]]==1)pat|=1<<(i-1);
 int E[8]={};for(int x=0;x<1024;x++)if(R[x]){int q=0;for(int i=0;i<3;i++)q|=__builtin_parity(x&basis[i])<<i;E[q]+=R[x];}
 int mx=-1,ct=0;for(auto&m:P[pat]){bool ok=true;for(int i=0;i<8;i++)if(i!=L&&m[i]<E[i]){ok=false;break;}if(ok){ct++;mx=max(mx,m[L]);}}
 if(mx<0){closed++;continue;}
 hist[{n,mx}]++;maxmass[n]=max(maxmass[n],mx);
 cout<<id<<" "<<n<<" "<<cv<<" "<<mx<<" "<<ct;for(int y:K)cout<<" "<<y;for(int x:xs)cout<<" "<<x;cout<<"\n";
 }
 cerr<<"no population "<<closed<<"\n";for(auto[x,c]:hist)cerr<<"modes "<<x.first<<" mass "<<x.second<<" flats "<<c<<endl;
}
