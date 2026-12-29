// Select unions of two complete 99-tail projections. Unlike fixed-label
// code mixtures, ALL omitted trits may be reassigned. D1 conflict graph
// is bipartite: maximum independent support size via exact matching.
#include<bits/stdc++.h>
using namespace std;constexpr int N=729;using B=bitset<N>;int F[N][6],D[N][N],T[2187][7];B adj[N];vector<B>S;unordered_set<B>seen;vector<int>V[N];
int main(int argc,char**argv){int threshold=atoi(argv[1]),limit=atoi(argv[2]);for(int x=0;x<N;x++){int q=x;for(int j=5;j>=0;j--)F[x][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<6;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d==1)adj[i].set(j);}
 for(int w=0;w<2187;w++){int q=w,z[7];for(int j=6;j>=0;j--)z[j]=q%3,q/=3;for(int j=0;j<7;j++){int t=0;for(int k=0;k<7;k++)if(k!=j)t=3*t+z[k];T[w][j]=t;}}
 int n;cin>>n;vector<array<int,99>>P(n);for(auto&A:P)for(int&w:A)cin>>w;for(auto&A:P)for(int j=0;j<7;j++){B b;for(int w:A)b.set(T[w][j]);assert(b.count()==99);if(seen.insert(b).second)S.push_back(b);}
 struct R{int m,slack,edges,i,j;B u;};vector<R>Q;unordered_set<B>unions;long long pairs=0,overlap=0,matchskip=0;auto st=chrono::steady_clock::now();
 for(int i=0;i<(int)S.size();i++)for(int j=0;j<i;j++){pairs++;B c=S[i]&S[j];int ov=c.count();if(ov<threshold)continue;overlap++;B u=S[i]|S[j];if(!unions.insert(u).second)continue;B a=S[i]&~c,b=S[j]&~c;int m=a.count();assert((int)b.count()==m);int match[N];fill(match,match+N,-1);int k=0,edges=0;for(int x=a._Find_first();x<N;x=a._Find_next(x)){B vis;function<bool(int)>dfs=[&](int x){B q=adj[x]&b&~vis;for(int y=q._Find_first();y<N;y=q._Find_next(y)){if(vis[y])continue;vis.set(y);if(match[y]<0||dfs(match[y])){match[y]=x;return true;}}return false;};k+=dfs(x);edges+=(adj[x]&b).count();}
 if(k==m){matchskip++;continue;}Q.push_back({m,m-k,edges,i,j,u});
 }
 cout<<"projections "<<S.size()<<" pairs "<<pairs<<" overlap "<<overlap<<" distinct unions "<<unions.size()<<" matching impossible "<<matchskip<<" viable "<<Q.size()<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
 // Diverse low-size union subsets and high matching-deficit candidates.
 sort(Q.begin(),Q.end(),[](auto&a,auto&b){return tuple(a.m,-a.slack,a.edges)<tuple(b.m,-b.slack,b.edges);});ofstream out("/tmp/a373-puncture6-support-union-candidates.txt");unordered_set<B>done;auto add=[&](const R&r){if(!done.insert(r.u).second)return;out<<r.i<<" "<<r.j<<" "<<r.m<<" "<<r.slack<<" "<<r.edges;for(int x=r.u._Find_first();x<N;x=r.u._Find_next(x))out<<" "<<x;out<<"\n";};
 for(int i=0;i<min(limit/2,(int)Q.size());i++)add(Q[i]);sort(Q.begin(),Q.end(),[](auto&a,auto&b){return tuple(-a.slack,a.m,a.edges)<tuple(-b.slack,b.m,b.edges);});for(auto&r:Q){if((int)done.size()>=limit)break;add(r);}cout<<"selected "<<done.size()<<"\n";
}
