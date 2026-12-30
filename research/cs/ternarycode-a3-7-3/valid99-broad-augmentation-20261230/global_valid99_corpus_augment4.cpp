// Exact r=4 augmentation scan, conditional on r<=3 tested. A minimum
// 5-for-4 improvement has connected blocker incidence. Its union is
// generated either by one exact 4-mask, or by a supported 3-mask
// (actual triple or wedge of two pairs) plus an intersecting mask adding
// one new blocker. Proof: if all masks <=2 connectedness gives a spanning
// tree; if some mask size3, use it and any mask containing the fourth
// blocker and touching this triple. Singletons cannot connect components.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;static bool bad[N][N];vector<int>K[N];
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
int key3(int a,int b,int c){return (a*100+b)*100+c;}
int key4(array<int,4> a){sort(a.begin(),a.end());return ((a[0]*100+a[1])*100+a[2])*100+a[3];}
int main(int argc,char**argv){
 for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(hd(i,j)<3){bad[i][j]=bad[j][i]=1;K[i].push_back(j);K[j].push_back(i);}
 ifstream f(argv[1],ios::binary);uint32_t n,done,base,m;long long edges;f.read((char*)&n,4);f.read((char*)&done,4);f.read((char*)&base,4);f.read((char*)&edges,8);f.read((char*)&m,4);for(uint32_t i=0;i<m;i++){uint32_t k;long long v;f.read((char*)&k,4);f.read((char*)&v,8);}
 int start=argc>2?atoi(argv[2]):0,limit=argc>3?atoi(argv[3]):n;long long cells=0,groups=0,tests=0;auto t=chrono::steady_clock::now();vector<int>G2[10000];vector<int>used;
 for(int j=0;j<(int)n;j++){array<int,99>S;for(int&w:S){uint16_t v;f.read((char*)&v,2);w=v;}if(j<start)continue;if(j>=limit)break;
  assert(is_sorted(S.begin(),S.end())&&S.back()<N&&unique(S.begin(),S.end())==S.end());for(int i=0;i<99;i++)for(int z=0;z<i;z++)assert(!bad[S[i]][S[z]]);
  bool in[N]={};int cnt[N]={},u[N][4]={};for(int i=0;i<99;i++){in[S[i]]=true;for(int x:K[S[i]]){if(cnt[x]<4)u[x][cnt[x]]=i;cnt[x]++;}}
  for(int p:used)G2[p].clear();used.clear();
  array<vector<int>,99>G1,adj;array<vector<array<int,3>>,99>inc3;unordered_map<int,vector<int>>G3,G4;unordered_set<int>C3,C4;
  for(int x=0;x<N;x++)if(!in[x]){int a=u[x][0],b=u[x][1],c=u[x][2],d=u[x][3];assert(cnt[x]>0);
   if(cnt[x]==1)G1[a].push_back(x);else if(cnt[x]==2){int p=a*100+b;if(G2[p].empty()){used.push_back(p);adj[a].push_back(b);adj[b].push_back(a);}G2[p].push_back(x);}
   else if(cnt[x]==3){int p=key3(a,b,c);auto &v=G3[p];if(v.empty()){C3.insert(p);for(int w:{a,b,c})inc3[w].push_back({a,b,c});}v.push_back(x);}
   else if(cnt[x]==4){int p=key4({a,b,c,d});G4[p].push_back(x);C4.insert(p);}
  }
  for(int a=0;a<99;a++)for(int i=0;i<(int)adj[a].size();i++)for(int h=i+1;h<(int)adj[a].size();h++){array<int,3>R={a,adj[a][i],adj[a][h]};sort(R.begin(),R.end());C3.insert(key3(R[0],R[1],R[2]));}
  for(int k:C3){int a=k/10000,b=k/100%100,c=k%100;for(int i:{a,b,c}){
    for(int d:adj[i])if(d!=a&&d!=b&&d!=c)C4.insert(key4({a,b,c,d}));
    for(auto M:inc3[i]){int miss=-1,nmiss=0;for(int d:M)if(d!=a&&d!=b&&d!=c)miss=d,nmiss++;if(nmiss==1)C4.insert(key4({a,b,c,miss}));}
  }}
  cells+=C4.size();
  for(int k:C4){array<int,4>R={k/1000000,k/10000%100,k/100%100,k%100};vector<int>Q;vector<int>B;
   auto append=[&](const vector<int>&v,int m){for(int x:v)Q.push_back(x),B.push_back(m);};
   for(int a=0;a<4;a++)append(G1[R[a]],1<<a);
   for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)append(G2[R[a]*100+R[b]],(1<<a)|(1<<b));
   for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int c=b+1;c<4;c++){auto p=G3.find(key3(R[a],R[b],R[c]));if(p!=G3.end())append(p->second,(1<<a)|(1<<b)|(1<<c));}
   auto p=G4.find(k);if(p!=G4.end())append(p->second,15);
   if(Q.size()<5)continue;groups++;
   // All proper subsets of minimum 5-addition trade obey Hall.
   // Check every proper submask capacity incrementally.
   int num[16]={};vector<int>chosen;auto dfs=[&](auto&&self,int next)->bool{
    if(chosen.size()==5)return true;if(Q.size()-next<5-chosen.size())return false;
    for(int i=next;i<(int)Q.size();i++){bool ok=true;for(int h:chosen)if(bad[Q[i]][Q[h]]){ok=false;break;}if(!ok)continue;tests++;
     int m=B[i];for(int z=m;z<15;z=(z+1)|m)if(num[z]>=__builtin_popcount((unsigned)z)){ok=false;break;}if(!ok)continue;
     for(int z=m;z<15;z=(z+1)|m)num[z]++;chosen.push_back(i);
     if(self(self,i+1))return true;chosen.pop_back();for(int z=m;z<15;z=(z+1)|m)num[z]--;
    }return false;};
   if(!dfs(dfs,0))continue;
   vector<int>A;for(int v=0;v<99;v++)if(find(R.begin(),R.end(),v)==R.end())A.push_back(S[v]);for(int v:chosen)A.push_back(Q[v]);assert(A.size()==100);for(int x:A)for(int y:A)if(x!=y)assert(!bad[x][y]);assert(set<int>(A.begin(),A.end()).size()==100);
   ofstream o("/tmp/a373-valid99-corpus-augment4-ANSWER.txt");for(int x:A){array<int,7>r;for(int v=6;v>=0;v--)r[v]=x%3,x/=3;for(int v:r)o<<v;o<<endl;}cout<<"ACTUAL100 VERIFIED code "<<j<<endl;return 0;
  }
  if(j%10000==9999)cout<<"scanned "<<j+1<<" cells "<<cells<<" groups "<<groups<<" tests "<<tests<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
 cout<<"END scanned "<<min((int)n,limit)-start<<" cells "<<cells<<" groups "<<groups<<" tests "<<tests<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
