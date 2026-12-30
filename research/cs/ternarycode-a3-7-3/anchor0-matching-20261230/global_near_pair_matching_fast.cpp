// Two-parent exact recombination using conflict-edge endpoint covers
// followed by a verified bipartite matching certificate. Any valid
// subset omits at least one endpoint of every original internal conflict.
// Shared chosen words are isolated; cross part is bipartite. On a
// sufficiently large independent set, reconstruct and verify actual100.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187;static bool bad[N][N];using B=bitset<N>;
struct Parent{vector<int>W;vector<B>omit;int label;};
int hd(int a,int b){int d=0;for(int j=0;j<7;j++,a/=3,b/=3)d+=a%3!=b%3;return d;}
vector<int> bits(B x){vector<int>r;for(size_t i=x._Find_first();i<N;i=x._Find_next(i))r.push_back(i);return r;}
int main(){for(int i=0;i<N;i++)for(int j=0;j<i;j++)if(hd(i,j)<3)bad[i][j]=bad[j][i]=true;int n;cin>>n;vector<Parent>P;set<vector<int>>seen;int skip=0;for(int j=0;j<n;j++){
 vector<int>W(100);for(int&x:W)cin>>x;sort(W.begin(),W.end());assert(unique(W.begin(),W.end())==W.end());if(!seen.insert(W).second){skip++;continue;}
 vector<pair<int,int>>E;for(int i=0;i<100;i++)for(int k=0;k<i;k++)if(bad[W[i]][W[k]])E.emplace_back(W[i],W[k]);if(E.size()>6){skip++;continue;}
 vector<B>O;for(int z=0;z<(1<<E.size());z++){B q;for(int i=0;i<(int)E.size();i++)q.set(z>>i&1?E[i].first:E[i].second);bool dup=false;for(auto a:O)if(a==q)dup=true;if(!dup)O.push_back(q);}
 vector<B>M;for(auto q:O){bool nonmin=false;for(auto t:O)if(q!=t&&(t&~q).none())nonmin=true;if(!nonmin)M.push_back(q);}
 P.push_back({W,M,j});
}
long long pairs=0,cases=0;int maxcap=0;map<int,int>hist;auto start=chrono::steady_clock::now();
for(int a=0;a<(int)P.size();a++)for(int b=a+1;b<(int)P.size();b++){
 B A,C;for(int w:P[a].W)A.set(w);for(int w:P[b].W)C.set(w);int best=0;pairs++;
 for(auto o:P[a].omit)for(auto t:P[b].omit){cases++;B L=A&~(o|t),R=C&~(o|t),common=L&R;L&=~common;R&=~common;
 vector<int>V=bits(L),U=bits(R);int m=V.size(),n=U.size();vector<vector<int>>g(m);for(int i=0;i<m;i++)for(int j=0;j<n;j++)if(bad[V[i]][U[j]])g[i].push_back(j);
 vector<int>mate(n,-1),rev(m,-1);int msize=0;auto aug=[&](auto&&self,int i,vector<char>&seen)->bool{for(int j:g[i])if(!seen[j]){seen[j]=1;if(mate[j]<0||self(self,mate[j],seen)){mate[j]=i;rev[i]=j;return true;}}return false;};
 for(int i=0;i<m;i++){vector<char>s(n);if(aug(aug,i,s))msize++;}
 set<int>vl,ur;for(int j=0;j<n;j++)if(mate[j]>=0){assert(bad[V[mate[j]]][U[j]]&&vl.insert(mate[j]).second&&ur.insert(j).second);}assert(vl.size()==size_t(msize));
 int cap=m+n+common.count()-msize;best=max(best,cap);
 if(cap>=100){vector<char>l(m),r(n);queue<int>q;for(int i=0;i<m;i++)if(rev[i]<0)l[i]=1,q.push(i);
 while(!q.empty()){int i=q.front();q.pop();for(int j:g[i])if(j!=rev[i]&&!r[j]){r[j]=1;assert(mate[j]>=0);if(!l[mate[j]])l[mate[j]]=1,q.push(mate[j]);}}
 vector<int>S=bits(common);for(int i=0;i<m;i++)if(l[i])S.push_back(V[i]);for(int j=0;j<n;j++)if(!r[j])S.push_back(U[j]);assert(S.size()==size_t(cap));for(int i:S)for(int j:S)if(i!=j)assert(!bad[i][j]);cout<<"ACTUAL100 VERIFIED "<<P[a].label<<" "<<P[b].label<<" size "<<cap<<"\n";ofstream f("/tmp/a373-aligned-anchor0-pair-ANSWER.txt");for(int i=0;i<100;i++)f<<S[i]<<" ";f<<"\n";return 0;}
 }
 maxcap=max(maxcap,best);hist[best]++;
}
cout<<"VERIFIED "<<P.size()<<" parents skipped "<<skip<<" pairs "<<pairs<<" cases "<<cases<<" maxcap "<<maxcap<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" hist";for(auto [k,v]:hist)cout<<" "<<k<<":"<<v;cout<<"\n";
}
