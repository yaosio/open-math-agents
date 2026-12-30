// Exact fast constructive scan of ANY valid99 corpus for augmentations
// deleting 0,1,2 words and adding 1,2,3 respectively. Group outsiders
// by exact one/two-word blocker masks. If no r1 extension, any successful
// r2 triple must include a size2 blocker (otherwise three additions
// within two singleton groups force a compatible pair sharing a group,
// already an r1 success). Thus only size2 groups need triple tests.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;static bool bad[N][N];vector<int>K[N];
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
int main(int argc,char**argv){for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(hd(i,j)<3){bad[i][j]=bad[j][i]=1;K[i].push_back(j);K[j].push_back(i);}
 ifstream f(argv[1],ios::binary);uint32_t n,done,base,m;long long edges;f.read((char*)&n,4);f.read((char*)&done,4);f.read((char*)&base,4);f.read((char*)&edges,8);f.read((char*)&m,4);for(uint32_t i=0;i<m;i++){uint32_t k;long long v;f.read((char*)&k,4);f.read((char*)&v,8);}
 int start=argc>2?atoi(argv[2]):0,limit=argc>3?atoi(argv[3]):n;long long pairTests=0,tripleTests=0,groups=0;auto t=chrono::steady_clock::now();
 for(int j=0;j<(int)n;j++){array<int,99>S;for(int&w:S){uint16_t v;f.read((char*)&v,2);w=v;}if(j<start)continue;if(j>=limit)break;assert(is_sorted(S.begin(),S.end())&&S.back()<N&&unique(S.begin(),S.end())==S.end());for(int i=0;i<99;i++)for(int z=0;z<i;z++)assert(!bad[S[i]][S[z]]);
  bool in[N]={};int c[N]={},u[N]={},v[N]={};for(int i=0;i<99;i++){int w=S[i];in[w]=true;for(int x:K[w]){if(c[x]==0)u[x]=i;else if(c[x]==1)v[x]=i;c[x]++;}}
  auto emit=[&](vector<int>remove,vector<int>add){vector<int>A;for(int i=0;i<99;i++)if(find(remove.begin(),remove.end(),i)==remove.end())A.push_back(S[i]);for(int w:add)A.push_back(w);assert(A.size()==100);for(int x:A)for(int y:A)if(x!=y)assert(!bad[x][y]);ofstream o("/tmp/a373-valid99-corpus-augment-ANSWER.txt");for(int x:A){array<int,7>z;for(int k=6;k>=0;k--)z[k]=x%3,x/=3;for(int k:z)o<<k;o<<endl;}cout<<"ACTUAL100 VERIFIED code "<<j<<" radius "<<remove.size()<<endl;};
  array<vector<int>,99>G1;map<pair<int,int>,vector<int>>G2;
  for(int x=0;x<N;x++)if(!in[x]){
   if(c[x]==0){emit({}, {x});return 0;}if(c[x]==1)G1[u[x]].push_back(x);else if(c[x]==2){int a=min(u[x],v[x]),b=max(u[x],v[x]);G2[{a,b}].push_back(x);}
  }
  for(int a=0;a<99;a++){auto&q=G1[a];for(int i=0;i<(int)q.size();i++)for(int k=i+1;k<(int)q.size();k++){pairTests++;if(!bad[q[i]][q[k]]){emit({a},{q[i],q[k]});return 0;}}}
  for(auto&[p,B]:G2){auto[a,b]=p;vector<int>Q=G1[a];Q.insert(Q.end(),G1[b].begin(),G1[b].end());int n1=Q.size();Q.insert(Q.end(),B.begin(),B.end());if(Q.size()<3)continue;groups++;
   for(int i=0;i<(int)Q.size();i++)for(int k=i+1;k<(int)Q.size();k++)if(!bad[Q[i]][Q[k]])for(int l=max(k+1,n1);l<(int)Q.size();l++){tripleTests++;if(!bad[Q[i]][Q[l]]&&!bad[Q[k]][Q[l]]){emit({a,b},{Q[i],Q[k],Q[l]});return 0;}}
  }
  if(j%10000==9999)cout<<"scanned "<<j+1<<" pair tests "<<pairTests<<" triple tests "<<tripleTests<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"END scanned "<<min((int)n,limit)-start<<" pair tests "<<pairTests<<" triple tests "<<tripleTests<<" groups "<<groups<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
