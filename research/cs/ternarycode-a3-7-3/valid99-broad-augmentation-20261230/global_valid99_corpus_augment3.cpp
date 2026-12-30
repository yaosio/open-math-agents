// Exact r=3 augmentation, conditional on verification of no r=0,1,2.
// A minimal improvement of 4 outsiders has blocker union of exactly 3
// and cannot split into disconnected parts: one part would itself improve
// with <=2 removals. Thus some exact size-3 blocker mask or two distinct
// intersecting size-2 blocker masks generate its entire removal triple.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;static bool bad[N][N];vector<int>K[N];
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
int key(int a,int b,int c){return (a*100+b)*100+c;}
int main(int argc,char**argv){
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(hd(i,j)<3){bad[i][j]=bad[j][i]=1;K[i].push_back(j);K[j].push_back(i);}
 ifstream f(argv[1],ios::binary);uint32_t n,done,base,m;long long edges;f.read((char*)&n,4);f.read((char*)&done,4);f.read((char*)&base,4);f.read((char*)&edges,8);f.read((char*)&m,4);for(uint32_t i=0;i<m;i++){uint32_t k;long long v;f.read((char*)&k,4);f.read((char*)&v,8);}
 int start=argc>2?atoi(argv[2]):0,limit=argc>3?atoi(argv[3]):n;long long cells=0,groups=0,tests=0;auto t=chrono::steady_clock::now();
 for(int j=0;j<(int)n;j++){array<int,99>S;for(int&w:S){uint16_t v;f.read((char*)&v,2);w=v;}if(j<start)continue;if(j>=limit)break;
  assert(is_sorted(S.begin(),S.end())&&S.back()<N&&unique(S.begin(),S.end())==S.end());for(int i=0;i<99;i++)for(int z=0;z<i;z++)assert(!bad[S[i]][S[z]]);
  bool in[N]={};int cnt[N]={},u[N][3]={};for(int i=0;i<99;i++){in[S[i]]=true;for(int x:K[S[i]]){if(cnt[x]<3)u[x][cnt[x]]=i;cnt[x]++;}}
  array<vector<int>,99>G1,adj;map<int,vector<int>>G2,G3;set<int>C;
  for(int x=0;x<N;x++)if(!in[x]){int a=u[x][0],b=u[x][1],c=u[x][2];assert(cnt[x]>0);
    if(cnt[x]==1)G1[a].push_back(x);else if(cnt[x]==2)G2[a*100+b].push_back(x);else if(cnt[x]==3){int k=key(a,b,c);G3[k].push_back(x);C.insert(k);}}
  for(auto&[k,v]:G2){int a=k/100,b=k%100;adj[a].push_back(b);adj[b].push_back(a);}
  for(int a=0;a<99;a++)for(int i=0;i<(int)adj[a].size();i++)for(int h=i+1;h<(int)adj[a].size();h++){array<int,3>R={a,adj[a][i],adj[a][h]};sort(R.begin(),R.end());C.insert(key(R[0],R[1],R[2]));}
  cells+=C.size();
  for(int k:C){int a=k/10000,b=k/100%100,c=k%100;array<int,3>R={a,b,c};vector<int>Q;for(int i:R)Q.insert(Q.end(),G1[i].begin(),G1[i].end());
   for(int i=0;i<3;i++)for(int h=i+1;h<3;h++){auto p=G2.find(R[i]*100+R[h]);if(p!=G2.end())Q.insert(Q.end(),p->second.begin(),p->second.end());}
   auto p=G3.find(k);if(p!=G3.end())Q.insert(Q.end(),p->second.begin(),p->second.end());
   if(Q.size()<4)continue;groups++;
   for(int i=0;i<(int)Q.size();i++)for(int h=i+1;h<(int)Q.size();h++)if(!bad[Q[i]][Q[h]])for(int l=h+1;l<(int)Q.size();l++)if(!bad[Q[i]][Q[l]]&&!bad[Q[h]][Q[l]])for(int z=l+1;z<(int)Q.size();z++){tests++;if(bad[Q[i]][Q[z]]||bad[Q[h]][Q[z]]||bad[Q[l]][Q[z]])continue;
      vector<int>A;for(int v=0;v<99;v++)if(v!=a&&v!=b&&v!=c)A.push_back(S[v]);for(int v:{i,h,l,z})A.push_back(Q[v]);assert(A.size()==100);for(int x:A)for(int y:A)if(x!=y)assert(!bad[x][y]);assert(set<int>(A.begin(),A.end()).size()==100);
      ofstream o("/tmp/a373-valid99-corpus-augment3-ANSWER.txt");for(int x:A){array<int,7>r;for(int v=6;v>=0;v--)r[v]=x%3,x/=3;for(int v:r)o<<v;o<<endl;}cout<<"ACTUAL100 VERIFIED code "<<j<<endl;return 0;}
  }
  if(j%10000==9999)cout<<"scanned "<<j+1<<" cells "<<cells<<" groups "<<groups<<" tests "<<tests<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"END scanned "<<min((int)n,limit)-start<<" cells "<<cells<<" groups "<<groups<<" tests "<<tests<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
