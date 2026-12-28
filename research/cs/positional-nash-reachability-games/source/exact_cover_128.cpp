#include <bits/stdc++.h>
using namespace std; using U=__uint128_t;
struct Hash{size_t operator()(U x)const{return uint64_t(x)^std::rotl(uint64_t(x>>64),23);}};
int pc(U x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
int tz(U x){uint64_t a=x;return a?__builtin_ctzll(a):64+__builtin_ctzll(uint64_t(x>>64));}
int n, N, fullT, root=0, minowners=4, kowners; vector<vector<int>> partitions; uint64_t tested=0; vector<pair<int,int>> opts; int A[8][2], aidx[8]; vector<vector<int>> perms;
uint64_t raw=0, reachable=0, canonical=0, universal=0, impossible=0, coverfail=0, sat=0, nodes=0, maxopts=0;
U fullP; U P[128], hit[1<<14];
vector<pair<U,int>> choices[8]; int answer[8];
vector<int> order;
U cu[8]; vector<pair<U,int>> byprofile[8][128];
bool dfs2(int left,U need){++nodes;if(!need)return true;if(!left)return false;U all=0;for(int i=0;i<kowners;i++)if(left>>i&1)all|=cu[i];if((all&need)!=need)return false;
 int forced=-1,nb=INT_MAX;U mand=0;for(int i=0;i<kowners;i++)if(left>>i&1){U others=0;for(int j=0;j<kowners;j++)if(j!=i&&(left>>j&1))others|=cu[j];U req=need&~others;if(req){int cnt=0;for(auto [m,t]:choices[i])if((m&req)==req)cnt++;if(!cnt)return false;if(cnt<nb){nb=cnt;forced=i;mand=req;}}}
 if(forced>=0){for(auto [m,t]:choices[forced])if((m&mand)==mand){answer[forced]=t;if(dfs2(left^(1<<forced),need&~m))return true;}return false;}
 int best=-1,cost=INT_MAX;U tmp=need;while(tmp){int p=tz(tmp);tmp&=tmp-1;int c=0;for(int i=0;i<kowners;i++)if(left>>i&1)c+=byprofile[i][p].size();if(c<cost){best=p;cost=c;if(c==1)break;}}
 for(int i=0;i<kowners;i++)if(left>>i&1){for(auto [m,t]:byprofile[i][best]){answer[i]=t;if(dfs2(left^(1<<i),need&~m))return true;}}return false;}
bool canon(){for(auto &p:perms){for(int v=0;v<n;v++){int x=A[p[v]][0],y=A[p[v]][1]; // transformed domain via inverse p
 if(x<n)x=find(p.begin(),p.end(),x)-p.begin();if(y<n)y=find(p.begin(),p.end(),y)-p.begin();if(x>y)swap(x,y);if(make_pair(x,y)<opts[aidx[v]])return false;if(make_pair(x,y)>opts[aidx[v]])break;}}return true;}
void check(){++raw;int seen=1,old=0;while(old!=seen){old=seen;for(int v=0;v<n;v++)if(seen>>v&1)for(int z:A[v])if(z<n)seen|=1<<z;}if(seen!=(1<<n)-1)return;++reachable;if(!canon())return;++canonical;
 // Any incoming edge to a strict dominator is a cycle-closing edge on every play.
 int dom[8];for(int v=0;v<n;v++)dom[v]=(1<<n)-1;dom[0]=1;bool change=true;while(change){change=false;for(int v=1;v<n;v++){int m=(1<<n)-1;for(int u=0;u<n;u++)if(A[u][0]==v||A[u][1]==v)m&=dom[u];m|=1<<v;if(m!=dom[v]){dom[v]=m;change=true;}}}for(int v=0;v<n;v++)for(int z:A[v])if(z<n&&(dom[v]>>z&1)){++universal;return;}

 for(int p=0;p<N;p++){int v=0,sv=0;U e=0;while(v<n&&!(sv>>v&1)){sv|=1<<v;int b=p>>v&1;e|=U(1)<<(2*v+b);v=A[v][b];}P[p]=e;}
 
 // each edge's profile-incidence bitset. Target label subsets induce ORs.
 U E[16]={};for(int p=0;p<N;p++)for(int i=0;i<2*n;i++)if(P[p]>>i&1)E[i]|=U(1)<<p;
 vector<pair<U,int>> uniq;uniq.push_back({0,0});unordered_set<U,Hash> us;us.insert(0);for(int k=0;k<2*n;k++){size_t sz=uniq.size();for(size_t i=0;i<sz;i++){auto [w,t]=uniq[i];U h=w|E[k];if(us.insert(h).second)uniq.push_back({h,t|(1<<k)});}}
 // Precompute independent possible deviation-coverage masks for every owner block.
 vector<pair<U,int>> cache[128]; U low[8]={};for(int i=0;i<n;i++)for(int p=0;p<N;p++)if(!(p>>i&1))low[i]|=U(1)<<p;
 bool done[128]={};
 for(auto &blocks:partitions){kowners=blocks.size(); ++tested; U unioncov=0;for(int i=0;i<kowners;i++){int B=blocks[i];if(!done[B]){done[B]=true;auto &c=cache[B];unordered_map<U,int,Hash> seenm;for(auto [w,t]:uniq){if(!w)continue;U win=w;for(int j=0;j<n;j++)if(B>>j&1){int step=1<<j;win|=((win&low[j])<<step)|((win&~low[j])>>step);}// In a vertex-minimal counterexample, each owner's every binary action is essential against some fixed opponents.
 if(win==fullP)continue; bool essential=true;for(int j=0;j<n;j++)if(B>>j&1){U z=w;for(int l=0;l<n;l++)if(l!=j&&(B>>l&1)){int step=1<<l;z|=((z&low[l])<<step)|((z&~low[l])>>step);}int step=1<<j;U zz=((z&low[j])<<step)|((z&~low[j])>>step);if(!(z&~zz&low[j])||!(z&~zz&~low[j])){essential=false;break;}}if(!essential)continue;
 U m=win&~w;if(m)seenm.emplace(m,t);}vector<pair<U,int>> v(seenm.begin(),seenm.end());sort(v.begin(),v.end(),[](auto x,auto y){int a=pc(x.first),b=pc(y.first);return a!=b?a>b:x.first>y.first;});for(auto [m,t]:v){bool dom=false;for(auto [q,z]:c)if((m&q)==m){dom=true;break;}if(!dom)c.push_back({m,t});}}
 cu[i]=0;for(auto [m,t]:cache[B])cu[i]|=m;unioncov|=cu[i];maxopts=max(maxopts,(uint64_t)cache[B].size());}
 if(unioncov!=fullP){++impossible;continue;}for(int i=0;i<kowners;i++){choices[i]=cache[blocks[i]];for(int p=0;p<N;p++)byprofile[i][p].clear();for(auto [m,t]:choices[i])for(U q=m;q;q&=q-1)byprofile[i][tz(q)].push_back({m,t});}fill(answer,answer+kowners,0);if(!dfs2((1<<kowners)-1,fullP)){++coverfail;continue;}++sat;cerr<<"SAT n="<<n<<" edges ";for(int i=0;i<n;i++)cerr<<A[i][0]<<","<<A[i][1]<<" ";cerr<<" blocks ";for(int B:blocks)cerr<<B<<" ";cerr<<" targets ";for(int i=0;i<kowners;i++)cerr<<answer[i]<<" ";cerr<<endl;exit(0);}

}
void gen(int v,int known){if(v==n){if(known==n)check();return;}if(v>=known)return;for(int i=0;i<(int)opts.size();i++){auto [x,y]=opts[i];if(x==v||y==v)continue;int k=known;if(x<n&&x>=k){if(x!=k)continue;++k;}if(y<n&&y>=k){if(y!=k)continue;++k;}aidx[v]=i;A[v][0]=x;A[v][1]=y;gen(v+1,k);}}
void part(int i, vector<int>&b){if(i==n){if(b.size()>=minowners)partitions.push_back(b);return;}for(int j=0;j<(int)b.size();j++){b[j]|=1<<i;part(i+1,b);b[j]^=1<<i;}b.push_back(1<<i);part(i+1,b);b.pop_back();}
int main(int argc,char**argv){n=atoi(argv[1]);if(argc>2)minowners=atoi(argv[2]);vector<int> b;part(0,b);N=1<<n;fullP=N==128?~U(0):(U(1)<<N)-1;fullT=(1<<(2*n))-1;for(int x=1;x<=n;x++)for(int y=x+1;y<=n;y++)opts.emplace_back(x,y);vector<int> p(n);iota(p.begin(),p.end(),0);do{perms.push_back(p);}while(next_permutation(p.begin()+1,p.end()));auto st=chrono::steady_clock::now();gen(0,1);cout<<"n="<<n<<" raw="<<raw<<" connected="<<reachable<<" canonical="<<canonical<<" universal="<<universal<<" impossible="<<impossible<<" coverfail="<<coverfail<<" sat="<<sat<<" tested="<<tested<<" partitions="<<partitions.size()<<" nodes="<<nodes<<" maxopts="<<maxopts<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
