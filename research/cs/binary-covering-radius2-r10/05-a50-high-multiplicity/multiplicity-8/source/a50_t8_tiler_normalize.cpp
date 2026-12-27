#include<bits/stdc++.h>
using namespace std;
int main(){set<pair<int,int>>todo;for(int a=1;a<32;a++)if(__builtin_popcount((unsigned)a)>1)for(int b=a+1;b<32;b++)if(__builtin_popcount((unsigned)b)>1)todo.insert({a,b});
 int cls=0;while(!todo.empty()){auto [a,b]=*todo.begin();int A[8]={0,1,2,4,8,16,a,b};set<pair<int,int>>orb;for(int z:A){int X[8];for(int i=0;i<8;i++)X[i]=A[i]^z;int span[32];fill(span,span+32,-1);span[0]=0;
 function<void(int)>dfs=[&](int k){if(k==5){vector<int>L;for(int x:X){int y=span[x];if(__builtin_popcount((unsigned)y)>1)L.push_back(y);}assert(L.size()==2);sort(L.begin(),L.end());orb.insert({L[0],L[1]});return;}
 for(int x:X)if(span[x]<0){vector<int>added;for(int y=0;y<32;y++)if(span[y]>=0&&!(span[y]>>k&1)){int w=y^x;assert(span[w]<0);span[w]=span[y]|(1<<k);added.push_back(w);}dfs(k+1);for(int w:added)span[w]=-1;}}
 ;dfs(0);}
 for(auto p:orb)todo.erase(p);bool D[32]={};for(int i=0;i<8;i++)for(int j=0;j<i;j++)D[A[i]^A[j]]=true;vector<array<int,3>>P;for(int x=1;x<32;x++)for(int y=x+1;y<32;y++)if((x^y)>y&&!D[x]&&!D[y]&&!D[x^y])P.push_back({x,y,x^y});
 cout<<"CLASS "<<cls++<<" "<<a<<" "<<b<<" size "<<orb.size()<<" tilers "<<P.size()<<endl;for(auto p:P)cout<<p[0]<<" "<<p[1]<<" "<<p[2]<<endl;
 }}
