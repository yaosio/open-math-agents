#include<bits/stdc++.h>
using namespace std;
int pairD[85][85][3];using S=array<int,16>;set<S>out;
void ins(vector<int>U,int a,int b=-1){U.push_back(a);if(b>=0)U.push_back(b);sort(U.begin(),U.end());S x;copy(U.begin(),U.end(),x.begin());out.insert(x);}
int main(){int n;cin>>n;vector<S>V(n);for(auto &s:V)for(int &x:s)cin>>x;for(int a=0;a<85;a++)for(int b=0;b<85;b++)for(int&i:pairD[a][b])cin>>i;long long trials=0,one=0,two=0;auto t=chrono::steady_clock::now();
 for(auto S0:V){bool in[85]={};for(int x:S0)in[x]=true;vector<int>pool;for(int x=0;x<85;x++)if(!in[x])pool.push_back(x);
  for(int i=0;i<16;i++)for(int j=i;j<16;j++){
   vector<int>U;for(int k=0;k<16;k++)if(k!=i&&k!=j)U.push_back(S0[k]);int m[85]={};for(int x:U)m[x]++;for(int a:U)for(int b:U)if(a<b)for(int p:pairD[a][b])m[p]++;
   vector<pair<int,int>>need;for(int p=0;p<85;p++)if(m[p]<4)need.push_back({p,4-m[p]});
   int add[85][85]={};for(int x:pool){add[x][x]++;for(int y:U)for(int p:pairD[x][y])add[x][p]++;}
   if(i==j){for(int x:pool){trials++;bool ok=true;for(auto[p,r]:need)if(add[x][p]<r){ok=false;break;}if(ok){ins(U,x);one++;}}}
   else{for(int x:pool)for(int y:pool)if(x<y){trials++;bool ok=true;for(auto[p,r]:need){int v=add[x][p]+add[y][p];if(v<r){for(int a:pairD[x][y])if(a==p)v++;if(v<r){ok=false;break;}}}if(ok){ins(U,x,y);two++;}}}
  }
 }
 for(auto s:out){for(int x:s)cout<<x<<" ";cout<<"\n";}
 cerr<<"trials "<<trials<<" one "<<one<<" two "<<two<<" distinct "<<out.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
