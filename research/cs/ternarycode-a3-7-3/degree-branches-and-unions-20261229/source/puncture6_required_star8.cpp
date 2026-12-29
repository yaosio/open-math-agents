// Enumerate every valid eight-neighbor induced star around normalized
// shared-port triangle. Pair distance>=2, each signed port <=2, and
// neighborhood graph bipartite (necessary for any proper coloring).
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int F[729][6],D[729][729],V[60],ix[729],P[60][2],cnt[12],a,b;U adj[60],bad[60];vector<array<int,60>>stab;unordered_set<U>seen;vector<U>reps;long long leaves,nodes;
int low(U q){return __builtin_ctzll(q);}
bool bipartite(U s){U rest=s;while(rest){int i=low(rest);U A=U(1)<<i,B=0,q=A;while(q){U x=0;for(U t=q;t;t&=t-1)x|=adj[low(t)];x&=s;if(x&(q|A))return false;B|=x;q=0;for(U t=x;t;t&=t-1)q|=adj[low(t)];q&=s;if(q&B)return false;q&=~A;if(!q)break;A|=q;}rest&=~(A|B);}return true;}
// Alternative straightforward BFS in tiny induced neighborhood, independent
// of signed-port capacity; allows opposite-value full-triple edges.
bool color(U s){int c[60];fill(c,c+60,-1);for(U t=s;t;t&=t-1){int i=low(t);if(c[i]>=0)continue;c[i]=0;deque<int>q={i};while(!q.empty()){int u=q.front();q.pop_front();for(U z=adj[u]&s;z;z&=z-1){int v=low(z);if(c[v]<0){c[v]=1-c[u];q.push_back(v);}else if(c[v]==c[u])return false;}}}return true;}
U transform(U m,const array<int,60>&g){U q=0;for(;m;m&=m-1)q|=U(1)<<g[low(m)];return q;}
void dfs(U used,U cand,int l){nodes++;if(l==8){leaves++;if(seen.count(used))return;U best=used;for(auto&g:stab){U t=transform(used,g);seen.insert(t);best=min(best,t);}reps.push_back(best);return;}if(__builtin_popcountll(cand)<8-l)return;while(cand){int i=low(cand);U b=U(1)<<i;cand&=~b;int x=P[i][0],y=P[i][1];if(cnt[x]>=2||cnt[y]>=2)continue;U u=used|b;if(!color(u))continue;cnt[x]++;cnt[y]++;dfs(u,cand&~bad[i],l+1);cnt[x]--;cnt[y]--;}}
int main(){for(int x=0;x<729;x++){int q=x;for(int j=5;j>=0;j--)F[x][j]=q%3,q/=3;}fill(ix,ix+729,-1);int k=0;for(int x=0;x<729;x++){int d=0;for(int j=0;j<6;j++)d+=F[x][j]!=0;if(d==2){V[k]=x;ix[x]=k;int t=0;for(int j=0;j<6;j++)if(F[x][j])P[k][t++]=2*j+F[x][j]-1;k++;}}assert(k==60);for(int i=0;i<60;i++)for(int j=0;j<60;j++){int d=0;for(int z=0;z<6;z++)d+=F[V[i]][z]!=F[V[j]][z];if(d==2)adj[i]|=U(1)<<j;if(d<2)bad[i]|=U(1)<<j;}
 for(int s=0;s<2;s++){array<int,3>p={3,4,5};do{for(int m=0;m<8;m++){array<int,60>g;for(int i=0;i<60;i++){auto f=F[V[i]];int y=3*(3*f[0]+f[s?2:1])+f[s?1:2];for(int j:p)y=3*y+f[j]*((m>>(j-3)&1)?2:1)%3;assert(ix[y]>=0);g[i]=ix[y];}stab.push_back(g);}}while(next_permutation(p.begin(),p.end()));}
 a=ix[270];b=ix[324];U q=(U(1)<<a)|(U(1)<<b);for(int i:{a,b})for(int j=0;j<2;j++)cnt[P[i][j]]++;auto st=chrono::steady_clock::now();dfs(q,((U(1)<<60)-1)&~(bad[a]|bad[b]),2);
 assert((long long)seen.size()==leaves);cout<<"valid eight-neighbor masks "<<leaves<<" stabilizer classes "<<reps.size()<<" nodes "<<nodes<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
 ofstream out("/tmp/a373-puncture6-required-stars8.txt");for(U s:reps){for(U t=s;t;t&=t-1)out<<V[low(t)]<<" ";out<<"\n";}
}
