// Exactly maximize number of extra weight-three neighbors of the mandatory
// root0 consistent with each eight-word full anchor. Need at least 16
// original distance-three neighbors total. Unknown cap never excluded.
#include<bits/stdc++.h>
using namespace std;constexpr int N=280;using B=bitset<N>;int F[2187][7];vector<int>V;B adj[N];int idx[2187];long long nodes,cap;bool capped;int best;
void coloring(B q,vector<int>&v,vector<int>&c){int k=0;while(q.any()){k++;B p=q;while(p.any()){int i=p._Find_first();p.reset(i);q.reset(i);p&=~adj[i];v.push_back(i);c.push_back(k);}}}
void dfs(B q,int l){if(best>=9)return;if(++nodes>cap){capped=true;return;}best=max(best,l);if(l+q.count()<=best)return;vector<int>v,c;coloring(q,v,c);for(int j=v.size()-1;j>=0;j--){if(l+c[j]<=best)return;int i=v[j];q.reset(i);dfs(q&adj[i],l+1);if(capped)return;}}
int hd(int x,int y){int d=0;for(int i=0;i<7;i++)d+=F[x][i]!=F[y][i];return d;}
int main(int argc,char**argv){cap=atoll(argv[1]);for(int i=0;i<2187;i++){int x=i;for(int j=6;j>=0;j--)F[i][j]=x%3,x/=3;if(hd(0,i)==3)V.push_back(i);}assert(V.size()==N);
 // Highest global compatibility-degree ordering, deterministic.
 vector<int>deg(2187);for(int i:V)for(int j:V)deg[i]+=hd(i,j)>=3;sort(V.begin(),V.end(),[&](int i,int j){return deg[i]>deg[j]||(deg[i]==deg[j]&&i<j);});fill(idx,idx+2187,-1);for(int i=0;i<N;i++){idx[V[i]]=i;for(int j=0;j<N;j++)if(hd(V[i],V[j])>=3)adj[i].set(j);}
 vector<array<int,8>>As;array<int,8>A;while(cin>>A[0]){for(int j=1;j<8;j++)cin>>A[j];As.push_back(A);}map<int,int>hist;int unknown=0,exclude=0,maxPool=0;long long visits=0;ofstream out("/tmp/a373-anchor-root-degree-results.txt");auto st=chrono::steady_clock::now();
 for(int k=0;k<(int)As.size();k++){auto&A=As[k];assert(A[0]==0);B q;q.set();for(int j=1;j<8;j++){assert(idx[A[j]]>=0);q&=adj[idx[A[j]]];}maxPool=max(maxPool,(int)q.count());vector<int>v,c;coloring(q,v,c);int ub=c.empty()?0:c.back();nodes=0;capped=false;best=0;
 // initial greedy lower bound chooses a maximum-degree compatible vertex.
 B w=q;while(w.any()){int bi=-1,bd=-1;for(int i=w._Find_first();i<N;i=w._Find_next(i)){int d=(w&adj[i]).count();if(d>bd)bi=i,bd=d;}best++;w&=adj[bi];}
 if(best<9)dfs(q,0);visits+=nodes;int hi=(capped||best>=9)?ub:best;exclude+=hi<9;unknown+=capped;hist[7+best]++;out<<k<<" "<<(7+best)<<" "<<(7+hi)<<" "<<q.count()<<" "<<nodes<<"\n";if(k%250==0)cout<<"anchors "<<k+1<<" eliminated "<<exclude<<" capped "<<unknown<<" nodes "<<visits<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
 cout<<"END anchors "<<As.size()<<" eliminated "<<exclude<<" capped "<<unknown<<" maxPool "<<maxPool<<" nodes "<<visits<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<" hist";for(auto[k,v]:hist)cout<<" "<<k<<":"<<v;cout<<endl;
}
