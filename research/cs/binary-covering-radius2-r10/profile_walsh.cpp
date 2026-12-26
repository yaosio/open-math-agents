#include <bits/stdc++.h>
using namespace std;
int n,a[16],s[16],f[16],lo,hi,sl[16];long long nodes;
vector<pair<int,int>> edges[16];set<vector<int>> squares;
bool possible(int k,int ss){
 if(ss>hi)return false;
 int rest=0;for(int i=k;i<n;i++)rest+=a[i]*a[i];
 if(ss+rest<lo)return false;
 for(int d=1;d<16;d++){
   int c=0,r=0;
   for(auto [i,j]:edges[d]){
     if(j<k)c+=f[i]*f[j];
     else if(i<k)r+=abs(f[i])*a[j];
     else r+=a[i]*a[j];
   }
   if(abs(c)>r+sl[d])return false;
 }
 return true;
}
void dfs(int k,int ss,bool first){
 nodes++;
 if(k==n){vector<int>v;for(int i=0;i<n;i++)v.push_back(f[i]*f[i]);squares.insert(v);return;}
 for(int x=-a[k];x<=a[k];x+=2){
  if(first&&x<0)continue;
  f[k]=x;
  if(possible(k+1,ss+x*x))dfs(k+1,ss+x*x,first&&x==0);
 }
}
int main(int argc,char**argv){
 if(argc<2)return 1;int maxprofiles=argc>2?atoi(argv[2]):INT_MAX;
 ifstream file(argv[1]);int t;file>>n>>t;for(int i=0;i<n;i++)file>>s[i];
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)edges[s[i]^s[j]].push_back({i,j});
 ifstream p(string(argv[1])+".profiles");int idx=0;
 while(idx<maxprofiles && p>>a[0]){
  for(int i=1;i<n;i++)p>>a[i];nodes=0;squares.clear();
  sl[0]=-63;for(int i=0;i<n;i++)sl[0]+=a[i]*(a[i]-1)/2;
  lo=max(0,48-2*sl[0]);hi=48+2*sl[0];
  for(int d=1;d<16;d++){sl[d]=-64;for(auto [i,j]:edges[d])sl[d]+=a[i]*a[j];}
  dfs(0,0,true);
  cout<<idx++<<" "<<nodes<<" "<<squares.size()<<" "<<lo<<" "<<hi<<"\n" << flush;
  ofstream o(string(argv[1])+".walsh."+to_string(idx-1));
  for(auto &v:squares){for(int x:v)o<<x<<" ";o<<"\n";}
 }
}
