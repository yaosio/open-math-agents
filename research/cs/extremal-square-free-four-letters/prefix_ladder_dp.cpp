#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;using U=uint64_t;using Z=mpz_class;
struct W{int g,c,a,l;vector<pair<int,int>>eq;int partner;};int B,L,K,N,P,M,width;vector<W>wit;vector<vector<Z>>eqmask;vector<array<Z,4>>conmask;vector<Z>none;vector<array<unordered_map<U,Z>,4>>cache;Z A,H,S;vector<Z>states;vector<int>word;long long nodes=0,leaves=0,pruned=0,hits=0,miss=0;bool usecache=true;vector<Z>period,exactperiod;long long holeCalls=0;long long checks=0;
int oldpos(int x,int gap){return x<gap?x:x>gap?x-1:-1;}
void build(){P=4*(B+1);N=B+2*L-1;vector<int>tot(P);for(int g=0;g<=B;g++)for(int c=0;c<4;c++)for(int l=1;l<=L;l++)for(int a=max(0,g-2*l+1);a<=g;a++){W z;z.g=g;z.c=c;z.a=a;z.l=l;z.partner=-1;for(int j=0;j<l;j++){int x=oldpos(a+j,g),y=oldpos(a+j+l,g);if(x<0||y<0)z.partner=max(x,y);else z.eq.emplace_back(x,y);}assert(z.partner>=0);wit.push_back(move(z));tot[g*4+c]++;}
 M=wit.size();period.resize(L+1);width=*max_element(tot.begin(),tot.end())+1;eqmask.assign(N,vector<Z>(N));conmask.resize(N);none.resize(N);states.resize(N+1);cache.resize(N);
 vector<int>count(P);vector<Z>req(N);
 for(auto&w:wit){int pair=w.g*4+w.c,bit=pair*width+count[pair]++;mpz_setbit(A.get_mpz_t(),bit);mpz_setbit(period[w.l].get_mpz_t(),bit);for(auto[a,b]:w.eq){mpz_setbit(eqmask[b][a].get_mpz_t(),bit);mpz_setbit(req[b].get_mpz_t(),bit);}mpz_setbit(conmask[w.partner][w.c].get_mpz_t(),bit);mpz_setbit(req[w.partner].get_mpz_t(),bit);}
 exactperiod=period;for(int l=1;l<=L;l++)period[l]|=period[l-1];for(int p=0;p<P;p++){mpz_setbit(S.get_mpz_t(),p*width);mpz_setbit(H.get_mpz_t(),p*width+width-1);}
 for(int p=0;p<N;p++)none[p]=A^req[p];states[0]=A;
}
bool sf_append(U x,U y,int n){for(int l=1;2*l<=n;l++){U m=((1ULL<<l)-1)<<(n-2*l);if(!(((x^(x>>l))|(y^(y>>l)))&m))return false;}return true;}
Z keep(int n,int c,U same){Z a=none[n]|conmask[n][c];while(same){int j=__builtin_ctzll(same);same&=same-1;a|=eqmask[n][j];}return a;}
int forceCount(Z const&a,int l){Z flags=((a&period[l])+H-S)&H;return P-int(mpz_popcount(flags.get_mpz_t()));}
long long bound(Z const&a){checks++;
 // Cheap threshold from the strongest individual uniform period cutoff.
 int cL=forceCount(a,L);long long quick=(1LL<<min(40,cL))*(L+1-B)+2*B-1;
 if(cL&&quick>=K)return quick;
 // Sort the first possible half-length for each forced-long pair using cumulative counts.
 int prev=forceCount(a,B);if(prev==0)return 0;int forced=prev;long long last=0;
 for(int l=B+1;l<=L+1;l++){
  int c=l<=L?forceCount(a,l):0;
  for(int j=c;j<prev;j++){last=max((long long)l,2*last-B);if(2*last-1>=K)return 2*last-1;}
  prev=c;
 }
 long long basic=2*last-1;
 if(((1LL<<min(40,forced))*(L+1-B)+2*B-1)<K||forced>16)return basic;
 // Assign distinct feasible periods ordered by the left-end doubling rule. Small
 // subset DP: smaller final period dominates larger for every remaining pair.
 holeCalls++;
 Z flags=(((a&period[B])+H-S)&H)^H;
 vector<int>pairs;for(int g=0;g<P;g++)if(mpz_tstbit(flags.get_mpz_t(),g*width+width-1))pairs.push_back(g);
 vector<unsigned>allowed(forced);
 for(int l=B+1;l<=L;l++){
  Z h=((a&exactperiod[l])+H-S)&H;
  for(int j=0;j<forced;j++)if(mpz_tstbit(h.get_mpz_t(),pairs[j]*width+width-1))allowed[j]|=1u<<(l-B-1);
 }
 int target=(K+2)/2;vector<int>dp(1<<forced,target);dp[0]=B/2;
 for(int m=0;m<(1<<forced);m++)if(dp[m]<target){
  int mn=max(B+1,2*dp[m]-B);
  for(int j=0;j<forced;j++)if(!(m>>j&1)){
   int v=mn;
   if(v<=L){unsigned bits=allowed[j]&(~0u<<(v-B-1));v=bits?B+1+__builtin_ctz(bits):L+1;}
   int z=m|(1<<j);dp[z]=min(dp[z],v);
  }
 }
 return min((long long)K,2LL*dp.back()-1);
}
bool dfs(int k,int safe,U x,U y,array<U,4>&pos){nodes++;int n=word.size();if(safe>=K){pruned++;return true;}if(n==N){leaves++;cout<<"COUNTEREXAMPLE "<<safe<<" ";for(int c:word)cout<<c;cout<<endl;return false;}
 for(int c=0;c<min(4,k+1);c++){U X=x|((U)(c&1)<<n),Y=y|((U)(c>>1)<<n);if(!sf_append(X,Y,n+1))continue;
  U same=pos[c];if(usecache){auto&h=cache[n][c];auto it=h.find(same);if(it==h.end()){miss++;it=h.emplace(same,keep(n,c,same)).first;}else hits++;states[n+1]=states[n]&it->second;}else states[n+1]=states[n]&keep(n,c,same);
  long long boundY=bound(states[n+1]);int count=int(min((long long)K,boundY));
  word.push_back(c);pos[c]|=1ULL<<n;if(!dfs(max(k,c+1),count,X,Y,pos))return false;pos[c]=same;word.pop_back();
 }return true;}
int main(int argc,char**argv){B=atoi(argv[1]);L=atoi(argv[2]);K=atoi(argv[3]);if(argc>4)usecache=atoi(argv[4]);auto t=chrono::steady_clock::now();build();if(N>=64)return 2;array<U,4>pos{};bool z=dfs(0,0,0,0,pos);cout<<"B "<<B<<" L "<<L<<" K "<<K<<" result "<<z<<" bits "<<P*width<<" nodes "<<nodes<<" pruned "<<pruned<<" leaves "<<leaves<<" holeCalls "<<holeCalls<<" checks "<<checks<<" cachehits "<<hits<<" cachemiss "<<miss<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return !z;}
