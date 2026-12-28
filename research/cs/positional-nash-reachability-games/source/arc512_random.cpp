#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
struct U{uint64_t a[8]; U(uint64_t x=0):a{x,0,0,0,0,0,0,0}{} explicit operator bool()const{uint64_t x=0;for(int i=0;i<8;i++)x|=a[i];return x;} U& operator|=(U b){for(int i=0;i<8;i++)a[i]|=b.a[i];return *this;} U& operator&=(U b){for(int i=0;i<8;i++)a[i]&=b.a[i];return *this;} friend U operator|(U x,U y){return x|=y;} friend U operator&(U x,U y){return x&=y;} friend U operator~(U x){for(auto &v:x.a)v=~v;return x;} friend bool operator==(U x,U y){return equal(x.a,x.a+8,y.a);} friend bool operator!=(U x,U y){return !(x==y);} friend bool operator>(U x,U y){for(int i=7;i>=0;i--)if(x.a[i]!=y.a[i])return x.a[i]>y.a[i];return false;} friend U operator<<(U x,int n){U y;int k=n>>6,r=n&63;for(int i=7;i>=k;i--){y.a[i]=x.a[i-k]<<r;if(r&&i>k)y.a[i]|=x.a[i-k-1]>>(64-r);}return y;} friend U operator>>(U x,int n){U y;int k=n>>6,r=n&63;for(int i=0;i+k<8;i++){y.a[i]=x.a[i+k]>>r;if(r&&i+k+1<8)y.a[i]|=x.a[i+k+1]<<(64-r);}return y;} friend U operator-(U x,uint64_t y){for(int i=0;i<8;i++){uint64_t z=x.a[i];x.a[i]-=y;if(z>=y)break;y=1;}return x;} };
U flip(U w,int j){U y;if(j==8){for(int i=0;i<8;i++)y.a[i]=w.a[i^4];return y;}for(int q=0;q<8;q+=4){__m256i x=_mm256_loadu_si256((__m256i*)(w.a+q)),z;switch(j){
#define F(J,M) case J: {auto m=_mm256_set1_epi64x(M); z=_mm256_or_si256(_mm256_slli_epi64(_mm256_and_si256(x,m),1<<J),_mm256_srli_epi64(_mm256_andnot_si256(m,x),1<<J));break;}
 F(0,0x5555555555555555ULL) F(1,0x3333333333333333ULL) F(2,0x0f0f0f0f0f0f0f0fULL) F(3,0x00ff00ff00ff00ffULL) F(4,0x0000ffff0000ffffULL) F(5,0x00000000ffffffffULL)
#undef F
 case 6:z=_mm256_permute4x64_epi64(x,_MM_SHUFFLE(2,3,0,1));break;default:z=_mm256_permute4x64_epi64(x,_MM_SHUFFLE(1,0,3,2));break;}
 _mm256_storeu_si256((__m256i*)(y.a+q),z);}return y;}
struct Hash{size_t operator()(U x)const{uint64_t h=0;for(int i=0;i<8;i++)h^=rotl(x.a[i],7*i);return h;}};
int pc(U x){int s=0;for(auto a:x.a)s+=__builtin_popcountll(a);return s;}int tz(U x){for(int i=0;i<8;i++)if(x.a[i])return 64*i+__builtin_ctzll(x.a[i]);return 512;}
int n, N, fullT, root=0, minowners=4, kowners;uint64_t limit=0,eligible=0,randseed=0; vector<vector<int>> partitions; uint64_t tested=0,nempty=0; vector<pair<int,int>> opts; int A[9][2], aidx[9]; vector<vector<int>> perms;
uint64_t propfail=0, rounds=0; uint64_t raw=0, reachable=0, canonical=0, universal=0, impossible=0, coverfail=0, sat=0, nodes=0, maxopts=0;
U fullP; uint64_t P[512];
vector<pair<U,int>> choices[9]; int answer[9];
vector<int> order;
U cu[9]; vector<pair<U,int>> byprofile[9][512];
bool dfs2(int left,U need){++nodes;if(!need)return true;if(!left)return false;U all=0;for(int i=0;i<kowners;i++)if(left>>i&1)all|=cu[i];if((all&need)!=need)return false;
 int forced=-1,nb=INT_MAX;U mand=0;for(int i=0;i<kowners;i++)if(left>>i&1){U others=0;for(int j=0;j<kowners;j++)if(j!=i&&(left>>j&1))others|=cu[j];U req=need&~others;if(req){int cnt=0;for(auto [m,t]:choices[i])if((m&req)==req)cnt++;if(!cnt)return false;if(cnt<nb){nb=cnt;forced=i;mand=req;}}}
 if(forced>=0){for(auto [m,t]:choices[forced])if((m&mand)==mand){answer[forced]=t;if(dfs2(left^(1<<forced),need&~m))return true;}return false;}
 int best=-1,cost=INT_MAX;U tmp=need;while(tmp){int p=tz(tmp);tmp&=tmp-1;int c=0;for(int i=0;i<kowners;i++)if(left>>i&1)c+=byprofile[i][p].size();if(c<cost){best=p;cost=c;if(c==1)break;}}
 for(int i=0;i<kowners;i++)if(left>>i&1){for(auto [m,t]:byprofile[i][best]){answer[i]=t;if(dfs2(left^(1<<i),need&~m))return true;}}return false;}
bool canon(){for(auto &p:perms){for(int v=0;v<n;v++){int x=A[p[v]][0],y=A[p[v]][1]; // transformed domain via inverse p
 if(x<n)x=find(p.begin(),p.end(),x)-p.begin();if(y<n)y=find(p.begin(),p.end(),y)-p.begin();if(x>y)swap(x,y);if(make_pair(x,y)<opts[aidx[v]])return false;if(make_pair(x,y)>opts[aidx[v]])break;}}return true;}
void check(){++raw;int seen=1,old=0;while(old!=seen){old=seen;for(int v=0;v<n;v++)if(seen>>v&1)for(int z:A[v])if(z<n)seen|=1<<z;}if(seen!=(1<<n)-1)return;++reachable;if(!randseed&&!canon())return;++canonical;
 // Any incoming edge to a strict dominator is a cycle-closing edge on every play.
 int dom[9];for(int v=0;v<n;v++)dom[v]=(1<<n)-1;dom[0]=1;bool change=true;while(change){change=false;for(int v=1;v<n;v++){int m=(1<<n)-1;for(int u=0;u<n;u++)if(A[u][0]==v||A[u][1]==v)m&=dom[u];m|=1<<v;if(m!=dom[v]){dom[v]=m;change=true;}}}for(int v=0;v<n;v++)for(int z:A[v])if(z<n&&(dom[v]>>z&1)){++universal;return;}

 if(++eligible%10000==0)cerr<<"progress eligible="<<eligible<<" canonical="<<canonical<<" tested="<<tested<<" propfail="<<propfail<<" rounds="<<rounds<<" nodes="<<nodes<<endl;if(limit&&eligible>limit){cout<<"CAP eligible="<<eligible-1<<" tested="<<tested<<" propfail="<<propfail<<" rounds="<<rounds<<" nodes="<<nodes<<" empty="<<nempty<<endl;exit(0);}
 for(int p=0;p<N;p++){int v=0,sv=0;uint64_t e=0;while(v<n&&!(sv>>v&1)){sv|=1<<v;int b=p>>v&1;e|=uint64_t(1)<<(2*v+b);v=A[v][b];}P[p]=e;}
 
 // each edge's profile-incidence bitset. Target label subsets induce ORs.
 U E[18]={};for(int p=0;p<N;p++)for(int i=0;i<2*n;i++)if(P[p]>>i&1)E[i]|=U(1)<<p;
 // Precompute independent possible deviation-coverage masks for every owner block.
 vector<pair<U,int>> cache[512]; U low[9]={};for(int i=0;i<n;i++)for(int p=0;p<N;p++)if(!(p>>i&1))low[i]|=U(1)<<p;
 bool done[512]={},pruned[512]={},computed[512]={};U cov[512];U cl[512][18];for(int k=0;k<2*n;k++)cl[0][k]=E[k];computed[0]=true;
 auto pre=[&](auto&& self,int B)->void{if(computed[B])return;int j=__builtin_ctz(B),b=B&(B-1);self(self,b);for(int k=0;k<2*n;k++)cl[B][k]=cl[b][k]|flip(cl[b][k],j);computed[B]=true;};
vector<pair<U,int>> validw[512];
 auto get=[&](auto&& self,int B)->bool{if(done[B])return !validw[B].empty();done[B]=true;auto &out=validw[B];auto &c=cache[B];
 int k=__builtin_popcount((unsigned)B);vector<pair<U,int>> tmp;const vector<pair<U,int>> *cand=nullptr;
 if(k>1){int best=-1;for(int j=0;j<n;j++)if(B>>j&1){int b=B^(1<<j);if(!self(self,b))return false;if(best<0||validw[b].size()<validw[best].size())best=b;}cand=&validw[best];}
 else{pre(pre,B);for(int j=0;j<n;j++)if(B>>j&1)pre(pre,B^(1<<j));vector<int> ed;for(int k=0;k<2*n;k++)if(!(B>>(k/2)&1)&&E[k]&&cl[B][k]!=fullP)ed.push_back(k);bool poss=true;for(int j=0;j<n;j++)if(B>>j&1){bool l=false,r=false;for(int k:ed){U z=cl[B^(1<<j)][k];U exc=z&~flip(z,j);l=l||bool(exc&low[j]);r=r||bool(exc&~low[j]);if(l&&r)break;}if(!l||!r){poss=false;break;}}if(!poss)return false;
 struct Hit {U w,win;int t;};vector<Hit> uniq;uniq.push_back({0,0,0});unordered_set<U,Hash> us;us.insert(0);for(int k:ed){size_t sz=uniq.size();for(size_t i=0;i<sz;i++){auto [w,win,t]=uniq[i];U h=w|E[k],f=win|cl[B][k];if(f==fullP)continue;if(us.insert(h).second)uniq.push_back({h,f,t|(1<<k)});}}for(auto [w,win,t]:uniq)if(w)tmp.push_back({w,t});cand=&tmp;}
 for(auto [w,t]:*cand){U win=w;for(int j=0;j<n;j++)if(B>>j&1)win|=flip(win,j);if(win==fullP)continue;bool essential=true;for(int j=0;j<n;j++)if(B>>j&1){U z=w;for(int l=0;l<n;l++)if(l!=j&&(B>>l&1))z|=flip(z,l);U zz=flip(z,j);if(!(z&~zz&low[j])||!(z&~zz&~low[j])){essential=false;break;}}if(!essential)continue;U m=win&~w;if(m){out.push_back({w,t});c.push_back({m,t});cov[B]|=m;}}
 return !out.empty();};
 for(int j=0;j<n;j++)if(!get(get,1<<j)){tested+=partitions.size();impossible+=partitions.size();nempty+=partitions.size();return;}
 for(auto &blocks:partitions){kowners=blocks.size(); ++tested; U unioncov=0;for(int i=0;i<kowners;i++){int B=blocks[i];get(get,B);
 if(cache[B].empty()){++nempty;unioncov=0;break;}cu[i]=cov[B];unioncov|=cu[i];}
 if(unioncov!=fullP){++impossible;continue;}for(int i=0;i<kowners;i++){int B=blocks[i];if(!pruned[B]){auto &c=cache[B];sort(c.begin(),c.end(),[](auto x,auto y){int a=pc(x.first),b=pc(y.first);return a!=b?a>b:x.first>y.first;});vector<pair<U,int>> v;for(auto [m,t]:c){bool d=false;for(auto [q,z]:v)if((m&q)==m){d=true;break;}if(!d)v.push_back({m,t});}c.swap(v);pruned[B]=true;maxopts=max(maxopts,(uint64_t)c.size());}choices[i]=cache[B];for(int p=0;p<N;p++)byprofile[i][p].clear();for(auto [m,t]:choices[i])for(U q=m;q;q&=q-1)byprofile[i][tz(q)].push_back({m,t});}bool fail=false,change=true;while(change&&!fail){++rounds;change=false;U all=0;for(int i=0;i<kowners;i++){cu[i]=0;for(auto [m,t]:choices[i])cu[i]|=m;all|=cu[i];}if(all!=fullP){fail=true;break;}for(int i=0;i<kowners;i++){U other=0;for(int j=0;j<kowners;j++)if(i!=j)other|=cu[j];U req=fullP&~other;if(!req)continue;auto &c=choices[i];size_t old=c.size();c.erase(remove_if(c.begin(),c.end(),[&](auto x){return (x.first&req)!=req;}),c.end());if(c.empty()){fail=true;break;}if(c.size()!=old)change=true;}
 if(fail)break;for(int i=0;i<kowners;i++)for(int j=i+1;j<kowners;j++){U other=0;for(int k=0;k<kowners;k++)if(k!=i&&k!=j)other|=cu[k];U req=fullP&~other;if(!req)continue;auto &a=choices[i],&b=choices[j];size_t an=a.size(),bn=b.size();a.erase(remove_if(a.begin(),a.end(),[&](auto x){U need=req&~x.first;for(auto y:b)if((y.first&need)==need)return false;return true;}),a.end());if(a.empty()){fail=true;break;}b.erase(remove_if(b.begin(),b.end(),[&](auto x){U need=req&~x.first;for(auto y:a)if((y.first&need)==need)return false;return true;}),b.end());if(b.empty()){fail=true;break;}if(a.size()!=an||b.size()!=bn)change=true;} }
 if(fail){++propfail;++coverfail;continue;}for(int i=0;i<kowners;i++){for(int p=0;p<N;p++)byprofile[i][p].clear();for(auto [m,t]:choices[i])for(U q=m;q;q&=q-1)byprofile[i][tz(q)].push_back({m,t});}fill(answer,answer+kowners,0);if(!dfs2((1<<kowners)-1,fullP)){++coverfail;continue;}++sat;cerr<<"SAT n="<<n<<" edges ";for(int i=0;i<n;i++)cerr<<A[i][0]<<","<<A[i][1]<<" ";cerr<<" blocks ";for(int B:blocks)cerr<<B<<" ";cerr<<" targets ";for(int i=0;i<kowners;i++)cerr<<answer[i]<<" ";cerr<<endl;exit(0);}

}
void gen(int v,int known){if(v==n){if(known==n)check();return;}if(v>=known)return;for(int i=0;i<(int)opts.size();i++){auto [x,y]=opts[i];if(x==v||y==v)continue;int k=known;if(x<n&&x>=k){if(x!=k)continue;++k;}if(y<n&&y>=k){if(y!=k)continue;++k;}aidx[v]=i;A[v][0]=x;A[v][1]=y;gen(v+1,k);}}
void part(int i, vector<int>&b){if(i==n){if(b.size()>=minowners)partitions.push_back(b);return;}for(int j=0;j<(int)b.size();j++){b[j]|=1<<i;part(i+1,b);b[j]^=1<<i;}b.push_back(1<<i);part(i+1,b);b.pop_back();}
int main(int argc,char**argv){n=atoi(argv[1]);if(argc>2)minowners=atoi(argv[2]);if(argc>3)limit=atoll(argv[3]);if(argc>4)randseed=atoll(argv[4]);vector<int> b;part(0,b);N=1<<n;fullP=N==512?~U(0):(U(1)<<N)-1;fullT=(1<<(2*n))-1;for(int x=1;x<n;x++)for(int y=x+1;y<n;y++)opts.emplace_back(x,y);vector<int> p(n);iota(p.begin(),p.end(),0);do{perms.push_back(p);}while(next_permutation(p.begin()+1,p.end()));auto st=chrono::steady_clock::now();if(randseed){mt19937_64 rng(randseed);while(!limit||eligible<=limit){for(int i=0;i<n;i++){int j;do{j=rng()%opts.size();}while(opts[j].first==i||opts[j].second==i);aidx[i]=j;A[i][0]=opts[j].first;A[i][1]=opts[j].second;}check();}}else gen(0,1);cout<<"n="<<n<<" raw="<<raw<<" connected="<<reachable<<" canonical="<<canonical<<" universal="<<universal<<" impossible="<<impossible<<" coverfail="<<coverfail<<" sat="<<sat<<" empty="<<nempty<<" tested="<<tested<<" partitions="<<partitions.size()<<" propfail="<<propfail<<" rounds="<<rounds<<" nodes="<<nodes<<" maxopts="<<maxopts<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
