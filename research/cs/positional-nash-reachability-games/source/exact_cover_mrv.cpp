#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
int n, N, fullT, root=0; vector<pair<int,int>> opts; int A[8][2], aidx[8]; vector<vector<int>> perms;
uint64_t raw=0, reachable=0, canonical=0, universal=0, impossible=0, coverfail=0, sat=0, nodes=0, maxopts=0;
U fullP; U P[64], hit[1<<12];
vector<pair<U,int>> choices[8]; int answer[8];
vector<int> order;
U cu[8]; vector<pair<U,int>> byprofile[8][64];
bool dfs2(int left,U need){++nodes;if(!need)return true;if(!left)return false;U all=0;for(int i=0;i<n;i++)if(left>>i&1)all|=cu[i];if((all&need)!=need)return false;
 int best=-1,cost=INT_MAX;U tmp=need;while(tmp){int p=__builtin_ctzll(tmp);tmp&=tmp-1;int c=0;for(int i=0;i<n;i++)if(left>>i&1)c+=byprofile[i][p].size();if(c<cost){best=p;cost=c;if(c==1)break;}}
 for(int i=0;i<n;i++)if(left>>i&1){for(auto [m,t]:byprofile[i][best]){answer[i]=t;if(dfs2(left^(1<<i),need&~m))return true;}}return false;}
bool canon(){for(auto &p:perms){for(int v=0;v<n;v++){int x=A[p[v]][0],y=A[p[v]][1]; // transformed domain via inverse p
 if(x<n)x=find(p.begin(),p.end(),x)-p.begin();if(y<n)y=find(p.begin(),p.end(),y)-p.begin();if(x>y)swap(x,y);if(make_pair(x,y)<opts[aidx[v]])return false;if(make_pair(x,y)>opts[aidx[v]])break;}}return true;}
void check(){++raw;int seen=1,old=0;while(old!=seen){old=seen;for(int v=0;v<n;v++)if(seen>>v&1)for(int z:A[v])if(z<n)seen|=1<<z;}if(seen!=(1<<n)-1)return;++reachable;if(!canon())return;++canonical;
 for(int p=0;p<N;p++){int v=0,sv=0;U e=0;while(v<n&&!(sv>>v&1)){sv|=1<<v;int b=p>>v&1;e|=U(1)<<(2*v+b);v=A[v][b];}P[p]=e;}
 for(int p=0;p<N;p++){bool moves=false;for(int i=0;i<n;i++)if(P[p^(1<<i)]&~P[p]){moves=true;break;}if(!moves){++universal;return;}}
 // each edge's profile-incidence bitset. Target label subsets induce ORs.
 U E[16]={};for(int p=0;p<N;p++)for(int i=0;i<2*n;i++)if(P[p]>>i&1)E[i]|=U(1)<<p;
 hit[0]=0;for(int t=1;t<=fullT;t++){int k=__builtin_ctz(t);hit[t]=hit[t&(t-1)]|E[k];}
 U unioncov=0;for(int i=0;i<n;i++){auto &c=choices[i];c.clear();U low=0;for(int p=0;p<N;p++)if(!(p>>i&1))low|=U(1)<<p;int step=1<<i;unordered_map<U,int> seenm;for(int t=1;t<=fullT;t++){U w=hit[t], flip=((w&low)<<step)|((w&~low)>>step), m=flip&~w;if(m)seenm.emplace(m,t);}vector<pair<U,int>> v(seenm.begin(),seenm.end());sort(v.begin(),v.end(),[](auto x,auto y){int a=__builtin_popcountll(x.first),b=__builtin_popcountll(y.first);return a!=b?a>b:x.first>y.first;});for(auto [m,t]:v){bool dom=false;for(auto [q,z]:c)if((m&q)==m){dom=true;break;}if(!dom){c.push_back({m,t});unioncov|=m;}}maxopts=max(maxopts,(uint64_t)c.size());}
 if(unioncov!=fullP){++impossible;return;}order.resize(n);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[](int i,int j){return choices[i].size()<choices[j].size();});for(int i=0;i<n;i++){cu[i]=0;for(int p=0;p<N;p++)byprofile[i][p].clear();for(auto [m,t]:choices[i]){cu[i]|=m;for(U q=m;q;q&=q-1)byprofile[i][__builtin_ctzll(q)].push_back({m,t});}}fill(answer,answer+n,0);if(!dfs2((1<<n)-1,fullP)){++coverfail;return;}++sat;cerr<<"SAT n="<<n<<" edges ";for(int i=0;i<n;i++)cerr<<A[i][0]<<","<<A[i][1]<<" ";cerr<<"targets ";for(int i=0;i<n;i++)cerr<<answer[i]<<" ";cerr<<endl;exit(0);
}
void gen(int v,int known){if(v==n){if(known==n)check();return;}if(v>=known)return;for(int i=0;i<(int)opts.size();i++){auto [x,y]=opts[i];int k=known;if(x<n&&x>=k){if(x!=k)continue;++k;}if(y<n&&y>=k){if(y!=k)continue;++k;}aidx[v]=i;A[v][0]=x;A[v][1]=y;gen(v+1,k);}}
int main(int argc,char**argv){n=atoi(argv[1]);N=1<<n;fullP=N==64?~U(0):(U(1)<<N)-1;fullT=(1<<(2*n))-1;for(int x=0;x<=n;x++)for(int y=x;y<=n;y++)opts.emplace_back(x,y);vector<int> p(n);iota(p.begin(),p.end(),0);do{perms.push_back(p);}while(next_permutation(p.begin()+1,p.end()));auto st=chrono::steady_clock::now();gen(0,1);cout<<"n="<<n<<" raw="<<raw<<" connected="<<reachable<<" canonical="<<canonical<<" universal="<<universal<<" impossible="<<impossible<<" coverfail="<<coverfail<<" sat="<<sat<<" nodes="<<nodes<<" maxopts="<<maxopts<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
