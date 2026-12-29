// Exact occupancy-to-prefix CSP for 1,2,3 word tail groups, all local distance constraints.
// 27 singleton states, 108 pair states, 36 full-line states. No global no-triple-in-other-projection condition.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint32_t;int T[81][4],P[27][3],D[81][81],DP[27][27];
vector<U> states[4];vector<W>K[4][4][3];vector<int> typ,tail;vector<vector<pair<int,int>>> edges;uint64_t nodes,cap;bool capped;
int low(W x){uint64_t a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll((uint64_t)(x>>64));}int pc(W x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
static W lookup[4][4][3][12][512];
W unionK(int i,int j,int d,W x){W u=0;if(pc(x)<8){for(;x;x&=x-1)u|=K[i][j][d][low(x)];}else{for(int k=0;x;k++,x>>=9)u|=lookup[i][j][d][k][x&511];}return u;}
bool prop(vector<W>&a,int from=-1){deque<int>q;bool todo[81]={};if(from>=0){q.push_back(from);todo[from]=true;}else for(int i=0;i<(int)a.size();i++)q.push_back(i),todo[i]=true;
 while(!q.empty()){int i=q.front();q.pop_front();todo[i]=false;for(auto [j,d]:edges[i]){W allow=unionK(typ[i],typ[j],d,a[i]);W b=a[j]&allow;if(!b)return false;if(b!=a[j]){a[j]=b;if(!todo[j])q.push_back(j),todo[j]=true;}}}return true;}
bool dfs(vector<W>a,int from=-1){if(++nodes>cap){capped=true;return false;}if(!prop(a,from))return false;int k=-1;for(int i=0;i<(int)a.size();i++)if(pc(a[i])>1&&(k<0||pc(a[i])<pc(a[k])||(pc(a[i])==pc(a[k])&&edges[i].size()>edges[k].size())))k=i;if(k<0)return true;for(W x=a[k];x;x&=x-1){auto b=a;b[k]=x&-x;if(dfs(move(b),k))return true;if(capped)return false;}return false;}
int solve(const vector<int>&n){typ.clear();tail.clear();for(int i=0;i<81;i++)if(n[i])tail.push_back(i),typ.push_back(n[i]);int z=typ.size();edges.assign(z,{});vector<W>a(z);
 for(int i=0;i<z;i++){a[i]=(W(1)<<states[typ[i]].size())-1;for(int j=0;j<i;j++){int d=D[tail[i]][tail[j]];if(d<3)edges[i].push_back({j,d}),edges[j].push_back({i,d});}}
 // center normalized 000 and 111 (and 222 for cap3).
 assert(tail[0]==0);U anchor=1;if(n[0]>=2)anchor|=1u<<13;if(n[0]==3)anchor|=1u<<26;int k=find(states[n[0]].begin(),states[n[0]].end(),anchor)-states[n[0]].begin();assert(k<(int)states[n[0]].size());a[0]=W(1)<<k;
 nodes=0;capped=false;bool ok=dfs(a);return ok?10:capped?0:20;}
int main(int argc,char**argv){cap=stoull(argv[1]);for(int i=0;i<81;i++){int x=i;for(int j=3;j>=0;j--)T[i][j]=x%3,x/=3;}for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}for(int i=0;i<81;i++)for(int j=0;j<81;j++)for(int k=0;k<4;k++)D[i][j]+=T[i][k]!=T[j][k];for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int k=0;k<3;k++)DP[i][j]+=P[i][k]!=P[j][k];
 for(int i=0;i<27;i++){states[1].push_back(1u<<i);for(int j=i+1;j<27;j++)if(DP[i][j]==3){states[2].push_back((1u<<i)|(1u<<j));for(int k=j+1;k<27;k++)if(DP[i][k]==3&&DP[j][k]==3)states[3].push_back((1u<<i)|(1u<<j)|(1u<<k));}}
 assert(states[1].size()==27&&states[2].size()==108&&states[3].size()==36);
 for(int i=1;i<=3;i++)for(int j=1;j<=3;j++)for(int d=1;d<=2;d++)for(U a:states[i]){W r=0;for(int k=0;k<(int)states[j].size();k++){U b=states[j][k];bool ok=true;for(U x=a;x;x&=x-1)for(U y=b;y;y&=y-1)if(DP[__builtin_ctz(x)][__builtin_ctz(y)]+d<3)ok=false;if(ok)r|=W(1)<<k;}K[i][j][d].push_back(r);}
 for(int i=1;i<=3;i++)for(int j=1;j<=3;j++)for(int d=1;d<=2;d++)for(int k=0;k<12;k++)for(int m=1;m<512;m++){int bit=__builtin_ctz(m),z=9*k+bit;lookup[i][j][d][k][m]=lookup[i][j][d][k][m&(m-1)]|(z<(int)K[i][j][d].size()?K[i][j][d][z]:0);}
 int ncase=0;vector<int>n(81);while(cin>>n[0]){for(int j=1;j<81;j++)cin>>n[j];auto t=chrono::steady_clock::now();int rc=solve(n);cout<<ncase++<<" "<<rc<<" "<<nodes<<" "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
}
