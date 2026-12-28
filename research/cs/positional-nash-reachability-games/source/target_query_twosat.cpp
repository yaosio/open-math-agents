#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
struct U{uint64_t a[4]; U(uint64_t x=0):a{x,0,0,0}{} explicit operator bool()const{return (a[0]|a[1]|a[2]|a[3])!=0;} U& operator|=(U b){for(int i=0;i<4;i++)a[i]|=b.a[i];return *this;} U& operator&=(U b){for(int i=0;i<4;i++)a[i]&=b.a[i];return *this;} friend U operator|(U x,U y){return x|=y;} friend U operator&(U x,U y){return x&=y;} friend U operator~(U x){for(auto &v:x.a)v=~v;return x;} friend bool operator==(U x,U y){return x.a[0]==y.a[0]&&x.a[1]==y.a[1]&&x.a[2]==y.a[2]&&x.a[3]==y.a[3];} friend bool operator!=(U x,U y){return !(x==y);} friend bool operator>(U x,U y){for(int i=3;i>=0;i--)if(x.a[i]!=y.a[i])return x.a[i]>y.a[i];return false;} friend U operator<<(U x,int n){U y;int k=n>>6,r=n&63;for(int i=3;i>=k;i--){y.a[i]=x.a[i-k]<<r;if(r&&i>k)y.a[i]|=x.a[i-k-1]>>(64-r);}return y;} friend U operator>>(U x,int n){U y;int k=n>>6,r=n&63;for(int i=0;i+k<4;i++){y.a[i]=x.a[i+k]>>r;if(r&&i+k+1<4)y.a[i]|=x.a[i+k+1]<<(64-r);}return y;} friend U operator-(U x,uint64_t y){for(int i=0;i<4;i++){uint64_t z=x.a[i];x.a[i]-=y;if(z>=y)break;y=1;}return x;} };
U flip(U w,int j){U y;__m256i x=_mm256_loadu_si256((__m256i*)w.a),z;switch(j){
#define F(J,M) case J: {auto m=_mm256_set1_epi64x(M); z=_mm256_or_si256(_mm256_slli_epi64(_mm256_and_si256(x,m),1<<J),_mm256_srli_epi64(_mm256_andnot_si256(m,x),1<<J));break;}
 F(0,0x5555555555555555ULL) F(1,0x3333333333333333ULL) F(2,0x0f0f0f0f0f0f0f0fULL) F(3,0x00ff00ff00ff00ffULL) F(4,0x0000ffff0000ffffULL) F(5,0x00000000ffffffffULL)
#undef F
 case 6:z=_mm256_permute4x64_epi64(x,_MM_SHUFFLE(2,3,0,1));break;default:z=_mm256_permute4x64_epi64(x,_MM_SHUFFLE(1,0,3,2));break;}
 _mm256_storeu_si256((__m256i*)y.a,z);return y;}
struct Hash{size_t operator()(U x)const{return x.a[0]^rotl(x.a[1],11)^rotl(x.a[2],23)^rotl(x.a[3],47);}};
int pc(U x){return __builtin_popcountll(x.a[0])+__builtin_popcountll(x.a[1])+__builtin_popcountll(x.a[2])+__builtin_popcountll(x.a[3]);}int tz(U x){for(int i=0;i<4;i++)if(x.a[i])return 64*i+__builtin_ctzll(x.a[i]);return 256;}
int n, N, fullT, root=0, minowners=4, kowners;uint64_t limit=0,eligible=0; vector<vector<int>> partitions; uint64_t tested=0,nempty=0; vector<pair<int,int>> opts; int A[8][2], aidx[8]; vector<vector<int>> perms;
uint64_t qblocks=0,qcalls=0,qnodes=0,residual=0,twofail=0;uint64_t raw=0, reachable=0, canonical=0, universal=0, impossible=0, coverfail=0, sat=0, nodes=0, maxopts=0;
U fullP; uint64_t P[256];
vector<pair<U,int>> choices[8]; int answer[8];
vector<int> order;
U cu[8]; vector<pair<U,int>> byprofile[8][256];
bool dfs2(int left,U need){++nodes;if(!need)return true;if(!left)return false;U all=0;for(int i=0;i<kowners;i++)if(left>>i&1)all|=cu[i];if((all&need)!=need)return false;
 int forced=-1,nb=INT_MAX;U mand=0;for(int i=0;i<kowners;i++)if(left>>i&1){U others=0;for(int j=0;j<kowners;j++)if(j!=i&&(left>>j&1))others|=cu[j];U req=need&~others;if(req){int cnt=0;for(auto [m,t]:choices[i])if((m&req)==req)cnt++;if(!cnt)return false;if(cnt<nb){nb=cnt;forced=i;mand=req;}}}
 if(forced>=0){for(auto [m,t]:choices[forced])if((m&mand)==mand){answer[forced]=t;if(dfs2(left^(1<<forced),need&~m))return true;}return false;}
 int best=-1,cost=INT_MAX;U tmp=need;while(tmp){int p=tz(tmp);tmp&=tmp-1;int c=0;for(int i=0;i<kowners;i++)if(left>>i&1)c+=byprofile[i][p].size();if(c<cost){best=p;cost=c;if(c==1)break;}}
 for(int i=0;i<kowners;i++)if(left>>i&1){for(auto [m,t]:byprofile[i][best]){answer[i]=t;if(dfs2(left^(1<<i),need&~m))return true;}}return false;}
#include "target_query.hpp"
bool canon(){for(auto &p:perms){for(int v=0;v<n;v++){int x=A[p[v]][0],y=A[p[v]][1]; // transformed domain via inverse p
 if(x<n)x=find(p.begin(),p.end(),x)-p.begin();if(y<n)y=find(p.begin(),p.end(),y)-p.begin();if(x>y)swap(x,y);if(make_pair(x,y)<opts[aidx[v]])return false;if(make_pair(x,y)>opts[aidx[v]])break;}}return true;}
void check(){++raw;int seen=1,old=0;while(old!=seen){old=seen;for(int v=0;v<n;v++)if(seen>>v&1)for(int z:A[v])if(z<n)seen|=1<<z;}if(seen!=(1<<n)-1)return;++reachable;if(!canon())return;++canonical;
 // Any incoming edge to a strict dominator is a cycle-closing edge on every play.
 int dom[8];for(int v=0;v<n;v++)dom[v]=(1<<n)-1;dom[0]=1;bool change=true;while(change){change=false;for(int v=1;v<n;v++){int m=(1<<n)-1;for(int u=0;u<n;u++)if(A[u][0]==v||A[u][1]==v)m&=dom[u];m|=1<<v;if(m!=dom[v]){dom[v]=m;change=true;}}}for(int v=0;v<n;v++)for(int z:A[v])if(z<n&&(dom[v]>>z&1)){++universal;return;}

 if(++eligible%10000==0)cerr<<"progress eligible="<<eligible<<" canonical="<<canonical<<" tested="<<tested<<" qblocks="<<qblocks<<" qcalls="<<qcalls<<" qnodes="<<qnodes<<" twofail="<<twofail<<" unresolved="<<residual<<" nodes="<<nodes<<endl;if(limit&&eligible>limit){cout<<"CAP eligible="<<eligible-1<<" tested="<<tested<<" qblocks="<<qblocks<<" qcalls="<<qcalls<<" qnodes="<<qnodes<<" twofail="<<twofail<<" unresolved="<<residual<<" nodes="<<nodes<<" empty="<<nempty<<endl;exit(0);}
 for(int p=0;p<N;p++){int v=0,sv=0;uint64_t e=0;while(v<n&&!(sv>>v&1)){sv|=1<<v;int b=p>>v&1;e|=uint64_t(1)<<(2*v+b);v=A[v][b];}P[p]=e;}
 
 U cov[256];bool done[256]={};unique_ptr<TargetQuery> Q[256];vector<U> co[256],neg[256];
 auto addmask=[&](int B,uint64_t T){U m=0;for(int p=0;p<N;p++)if(!(P[p]&T)&&(Q[B]->reach[p]&T))m|=U(1)<<p;cov[B]|=m;for(U q=m;q;q&=q-1)co[B][tz(q)]|=m;};
 auto ask=[&](int B,vector<int> R){uint64_t T=0;++qcalls;uint64_t old=Q[B]->nodes;bool ok=Q[B]->query(P,R,T);qnodes+=Q[B]->nodes-old;if(ok)addmask(B,T);return ok;};
 auto get=[&](auto&& self,int B)->bool{if(done[B])return bool(cov[B]);done[B]=true;if(__builtin_popcount((unsigned)B)>1)for(int j=0;j<n;j++)if(B>>j&1)if(!self(self,B^(1<<j)))return false;Q[B]=make_unique<TargetQuery>(P,n,B);++qblocks;co[B].resize(N);neg[B].resize(N);for(int p=0;p<N;p++)if(!(cov[B]&(U(1)<<p))&&(Q[B]->reach[p]&~P[p]))ask(B,{p});return bool(cov[B]);};
 auto coveredpair=[&](int B,int p,int q){if(!(cov[B]&(U(1)<<p))||!(cov[B]&(U(1)<<q)))return false;if(co[B][p]&(U(1)<<q))return true;if(neg[B][p]&(U(1)<<q))return false;if(ask(B,{p,q}))return true;neg[B][p]|=U(1)<<q;neg[B][q]|=U(1)<<p;return false;};
 for(int j=0;j<n;j++)if(!get(get,1<<j)){tested+=partitions.size();impossible+=partitions.size();nempty+=partitions.size();return;}
 for(auto &blocks:partitions){kowners=blocks.size();++tested;U all=0;bool emp=false;for(int B:blocks){if(!get(get,B)){emp=true;break;}all|=cov[B];}if(emp){++nempty;++impossible;continue;}if(all!=fullP){++impossible;continue;}
 bool fail=false;for(int i=0;i<kowners&&!fail;i++)for(int j=i+1;j<kowners&&!fail;j++){U other=0;for(int z=0;z<kowners;z++)if(z!=i&&z!=j)other|=cov[blocks[z]];U req=fullP&~other;if(!req)continue;vector<int> R;for(U q=req;q;q&=q-1)R.push_back(tz(q));int M=R.size();vector<vector<int>> adj(2*M),rev(2*M);auto edge=[&](int a,int b){adj[a].push_back(b);rev[b].push_back(a);};int Bs[2]={blocks[i],blocks[j]};for(int a=0;a<2;a++)for(int p=0;p<M;p++){int x=R[p];if(!(cov[Bs[a]]&(U(1)<<x))){edge(2*p+a,2*p+1-a);continue;}for(int q=p+1;q<M;q++){int y=R[q];if(!(cov[Bs[a]]&(U(1)<<y)))continue;if(!coveredpair(Bs[a],x,y)){edge(2*p+a,2*q+1-a);edge(2*q+a,2*p+1-a);}}}vector<char> vis(2*M);vector<int> ord;auto dfs=[&](auto&&self,int v)->void{vis[v]=1;for(int w:adj[v])if(!vis[w])self(self,w);ord.push_back(v);};for(int p=0;p<2*M;p++)if(!vis[p])dfs(dfs,p);vector<int> comp(2*M,-1);auto rdfs=[&](auto&&self,int v,int c)->void{comp[v]=c;for(int w:rev[v])if(comp[w]<0)self(self,w,c);};int c=0;for(auto it=ord.rbegin();it!=ord.rend();it++)if(comp[*it]<0)rdfs(rdfs,*it,c++);for(int p=0;p<M;p++)if(comp[2*p]==comp[2*p+1]){fail=true;break;}}
 if(fail){++coverfail;++twofail;}else{++residual;cerr<<"UNDECIDED topology "<<eligible<<" owners ";for(int B:blocks)cerr<<B<<" ";cerr<<endl;}}

}
void gen(int v,int known){if(v==n){if(known==n)check();return;}if(v>=known)return;for(int i=0;i<(int)opts.size();i++){auto [x,y]=opts[i];if(x==v||y==v)continue;int k=known;if(x<n&&x>=k){if(x!=k)continue;++k;}if(y<n&&y>=k){if(y!=k)continue;++k;}aidx[v]=i;A[v][0]=x;A[v][1]=y;gen(v+1,k);}}
void part(int i, vector<int>&b){if(i==n){if(b.size()>=minowners)partitions.push_back(b);return;}for(int j=0;j<(int)b.size();j++){b[j]|=1<<i;part(i+1,b);b[j]^=1<<i;}b.push_back(1<<i);part(i+1,b);b.pop_back();}
int main(int argc,char**argv){n=atoi(argv[1]);if(argc>2)minowners=atoi(argv[2]);if(argc>3)limit=atoll(argv[3]);vector<int> b;part(0,b);N=1<<n;fullP=N==256?~U(0):(U(1)<<N)-1;fullT=(1<<(2*n))-1;for(int x=1;x<n;x++)for(int y=x+1;y<n;y++)opts.emplace_back(x,y);vector<int> p(n);iota(p.begin(),p.end(),0);do{perms.push_back(p);}while(next_permutation(p.begin()+1,p.end()));auto st=chrono::steady_clock::now();gen(0,1);cout<<"n="<<n<<" raw="<<raw<<" connected="<<reachable<<" canonical="<<canonical<<" universal="<<universal<<" impossible="<<impossible<<" coverfail="<<coverfail<<" sat="<<sat<<" empty="<<nempty<<" tested="<<tested<<" partitions="<<partitions.size()<<" qblocks="<<qblocks<<" qcalls="<<qcalls<<" qnodes="<<qnodes<<" twofail="<<twofail<<" unresolved="<<residual<<" nodes="<<nodes<<" maxopts="<<maxopts<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
