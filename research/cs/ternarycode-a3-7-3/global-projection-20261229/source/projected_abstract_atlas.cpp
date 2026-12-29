// Exact all-edge minimal demands incompatible with two ternary partitions.
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
int k,m;vector<pair<int,int>> edges;vector<int>pow3,parts;int Pidx[8][8];
void gen(vector<int>&a,int maxv){
 if((int)a.size()==k){int z=0;for(int j=0;j<m;j++){auto[u,v]=edges[j];if(a[u]!=a[v])z+=pow3[j];}parts.push_back(z);return;}
 for(int x=0;x<=min(2,maxv+1);x++){a.push_back(x);gen(a,max(maxv,x));a.pop_back();}
}
int main(){
 for(k=2;k<=6;k++){
  auto t=chrono::steady_clock::now();edges.clear();parts.clear();
  for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){Pidx[i][j]=Pidx[j][i]=edges.size();edges.push_back({i,j});}
  m=edges.size();pow3={1};for(int i=0;i<m;i++)pow3.push_back(pow3.back()*3);int N=pow3.back();vector<unsigned char>v(N,0);vector<int>a={0};gen(a,0);
  for(int x:parts)for(int y:parts)v[x+y]=1;
  for(int j=0;j<m;j++){int s=pow3[j];for(int i=0;i<N;i+=3*s)for(int q=0;q<s;q++){v[i+s+q]|=v[i+2*s+q];v[i+q]|=v[i+s+q];}}
  vector<vector<int>>maps;vector<int>p;for(int i=0;i<k;i++)p.push_back(i);
  do{vector<int>mm;for(auto[i,j]:edges)mm.push_back(Pidx[p[i]][p[j]]);maps.push_back(mm);}while(next_permutation(p.begin(),p.end()));
  int infeas=0,minn=0;set<int>reps;vector<int>d(m);
  for(int x=0;x<N;x++)if(!v[x]){
   infeas++;bool ok=true;int used=0;for(int j=0;j<m;j++){d[j]=(x/pow3[j])%3;if(d[j]){if(!v[x-pow3[j]]){ok=false;break;}auto[a,b]=edges[j];used|=(1<<a)|(1<<b);}}
   if(!ok||used!=(1<<k)-1)continue;minn++;int best=x;
   for(auto&mm:maps){int z=0;for(int j=0;j<m;j++)z+=d[j]*pow3[mm[j]];best=min(best,z);}
   reps.insert(best);
  }
  cerr<<k<<" partitions "<<parts.size()<<" states "<<N<<" infeasible "<<infeas<<" minimal labeled "<<minn<<" types "<<reps.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
  for(int r:reps){cout<<k;for(int j=0;j<m;j++)cout<<" "<<(r/pow3[j])%3;cout<<"\n";}
 }
}
