// Bounded independent-set constructive search for the reduced orbit graphs.
// Maintain blockers, do exact one-to-two and two-to-three augmentations,
// then perturb by replacing a small connected blocker set. Not a global proof.
#include<bits/stdc++.h>
using namespace std;
int main(int ac,char**av){ifstream f(av[1]);int N,M;f>>N>>M;vector<vector<int>>adj(N);vector<vector<unsigned char>>E(N,vector<unsigned char>(N));for(int e=0;e<M;e++){int i,j;f>>i>>j;E[i][j]=E[j][i]=1;adj[i].push_back(j);adj[j].push_back(i);}mt19937 r(atoi(av[2]));double secs=atof(av[3]);vector<int>C,B(N),best;vector<unsigned char>active(N);auto start=chrono::steady_clock::now();
auto add=[&](int x){assert(!active[x]&&!B[x]);active[x]=1;C.push_back(x);for(int y:adj[x])B[y]++;};
auto rem=[&](int x){assert(active[x]);active[x]=0;auto p=find(C.begin(),C.end(),x);*p=C.back();C.pop_back();for(int y:adj[x])B[y]--;};
auto grow=[&](){while(1){vector<int>free;for(int x=0;x<N;x++)if(!active[x]&&!B[x])free.push_back(x);if(free.empty())break;int a=free[r()%free.size()];if(r()%2)for(int i=0;i<5;i++){int b=free[r()%free.size()];if(adj[b].size()<adj[a].size())a=b;}add(a);}};
auto step=[&](bool depth2){vector<vector<int>>one(N);unordered_map<int,vector<int>>two;for(int x=0;x<N;x++)if(!active[x]&&B[x]<=2){vector<int>b;for(int y:adj[x])if(active[y])b.push_back(y);if(b.size()==1)one[b[0]].push_back(x);if(depth2&&b.size()==2){if(b[0]>b[1])swap(b[0],b[1]);two[b[0]*N+b[1]].push_back(x);}}
 for(int a:C)for(int x:one[a])for(int y:one[a])if(x<y&&!E[x][y]){rem(a);add(x);add(y);return true;}
 if(depth2)for(int a:C)for(int b:C)if(a<b){vector<int>q;auto it=two.find(a*N+b);if(it!=two.end())q=it->second;q.insert(q.end(),one[a].begin(),one[a].end());q.insert(q.end(),one[b].begin(),one[b].end());if(q.size()<3)continue;
 for(int i=0;i<(int)q.size();i++)for(int j=0;j<i;j++)if(!E[q[i]][q[j]])for(int k=0;k<j;k++)if(!E[q[i]][q[k]]&&!E[q[j]][q[k]]){int x=q[i],y=q[j],z=q[k];rem(a);rem(b);add(x);add(y);add(z);return true;}}
 return false;};
grow();long long rounds=0;while(chrono::duration<double>(chrono::steady_clock::now()-start).count()<secs){rounds++;while(step(true))grow();if(C.size()>best.size()){best=C;cout<<"best "<<best.size()<<" rounds "<<rounds<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;ofstream out(string(av[1])+".best");for(int v:best)out<<v<<" ";out<<endl;if(best.size()>=32)return 0;}
 if(C.size()+4<best.size()||rounds%50==0){while(!C.empty())rem(C.back());for(int x:best)add(x);}
 // eject a randomly chosen small blocker set. Prefer 1-2-blocker candidates
 // most times, with occasional longer escapes.
 int cut=(r()%10==0?4:(r()%3==0?3:2));vector<int>p;for(int x=0;x<N;x++)if(!active[x]&&B[x]>0&&B[x]<=cut)p.push_back(x);if(p.empty())continue;int x=p[r()%p.size()];vector<int>gone;for(int y:adj[x])if(active[y])gone.push_back(y);for(int y:gone)rem(y);add(x);grow();}
 cout<<"DONE best "<<best.size()<<" rounds "<<rounds<<endl;}
