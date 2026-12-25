#include <bits/stdc++.h>
#include <gmpxx.h>
using namespace std;using U=uint64_t;using Z=mpz_class;
struct W{int g,c,a,l;vector<pair<int,int>>eq;int partner;};int B,L,K,N,P,M,width;vector<W>wit;vector<vector<Z>>eqmask;vector<array<Z,4>>conmask;vector<Z>none;vector<array<unordered_map<U,Z>,4>>cache;Z A,H,S;vector<Z>states;vector<int>word;long long nodes=0,leaves=0,pruned=0,hits=0,miss=0;bool usecache=true;int Hcap;vector<vector<Z>>need;vector<Z>finished,done;Z radix;long long memohits=0,memonodes=0;
int oldpos(int x,int gap){return x<gap?x:x>gap?x-1:-1;}
void build(){P=4*(B+1);N=B+2*L-1;vector<int>tot(P);for(int g=0;g<=B;g++)for(int c=0;c<4;c++)for(int l=1;l<=L;l++)for(int a=max(0,g-2*l+1);a<=g;a++){W z;z.g=g;z.c=c;z.a=a;z.l=l;z.partner=-1;for(int j=0;j<l;j++){int x=oldpos(a+j,g),y=oldpos(a+j+l,g);if(x<0||y<0)z.partner=max(x,y);else z.eq.emplace_back(x,y);}assert(z.partner>=0);wit.push_back(move(z));tot[g*4+c]++;}
 M=wit.size();width=*max_element(tot.begin(),tot.end())+1;eqmask.assign(N,vector<Z>(N));conmask.resize(N);none.resize(N);states.resize(N+1);cache.resize(N);
 vector<int>count(P);vector<Z>req(N);finished.resize(N);done.resize(N+1);need.assign(N+1,vector<Z>(N));
 for(auto&w:wit){int pair=w.g*4+w.c,bit=pair*width+count[pair]++;mpz_setbit(A.get_mpz_t(),bit);int f=w.partner;for(auto[a,b]:w.eq){mpz_setbit(eqmask[b][a].get_mpz_t(),bit);mpz_setbit(req[b].get_mpz_t(),bit);f=max(f,b);for(int p=a+1;p<=b;p++)mpz_setbit(need[p][a].get_mpz_t(),bit);}mpz_setbit(finished[f].get_mpz_t(),bit);mpz_setbit(conmask[w.partner][w.c].get_mpz_t(),bit);mpz_setbit(req[w.partner].get_mpz_t(),bit);}
 radix=(Z(1)<<width)-1;for(int p=0;p<P;p++){mpz_setbit(S.get_mpz_t(),p*width);mpz_setbit(H.get_mpz_t(),p*width+width-1);}
 for(int p=0;p<N;p++)none[p]=A^req[p];states[0]=A;
}
bool sf_append(U x,U y,int n){for(int l=1;2*l<=n&&l<=Hcap;l++){U m=((1ULL<<l)-1)<<(n-2*l);if(!(((x^(x>>l))|(y^(y>>l)))&m))return false;}return true;}
Z keep(int n,int c,U same){Z a=none[n]|conmask[n][c];while(same){int j=__builtin_ctzll(same);same&=same-1;a|=eqmask[n][j];}return a;}
struct Key{U x,y;int k;Z a,d;bool operator==(Key const&o)const{return x==o.x&&y==o.y&&k==o.k&&a==o.a&&d==o.d;}};
struct Hash{size_t operator()(Key const&s)const{U h=s.x*0x9e3779b97f4a7c15ULL+s.y+s.k;for(auto z:{&s.a,&s.d})for(int j=0;j<mpz_size(z->get_mpz_t());j++){h^=mpz_getlimbn(z->get_mpz_t(),j)+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);}return h;}};
vector<unordered_set<Key,Hash>>memo;
Z flags(Z const&a){return (a+H-S)&H;}
bool dfs(int k,int safe,U x,U y,array<U,4>&pos){nodes++;int n=word.size();if(safe>=K){pruned++;return true;}if(n==N){leaves++;cout<<"BOUND-COUNTEREXAMPLE "<<safe<<" ";for(int c:word)cout<<c;cout<<endl;return false;}
 U mask=0;int first=max(0,n-2*Hcap+1);for(int j=first;j<n;j++)mask|=1ULL<<j;
 for(int j=0;j<first;j++){Z z=states[n]&need[n][j];if(z!=0)mask|=1ULL<<j;}
 Key key{x&mask,y&mask,k,states[n],done[n]};if(memo[n].find(key)!=memo[n].end()){memohits++;return true;}
 for(int c=0;c<min(4,k+1);c++){U X=x|((U)(c&1)<<n),Y=y|((U)(c>>1)<<n);if(!sf_append(X,Y,n+1))continue;
  U same=pos[c];if(usecache){auto&h=cache[n][c];auto it=h.find(same);if(it==h.end()){miss++;it=h.emplace(same,keep(n,c,same)).first;}else hits++;states[n+1]=states[n]&it->second;}else states[n+1]=states[n]&keep(n,c,same);
  done[n+1]=done[n]|flags(states[n+1]&finished[n]);Z clear=(done[n+1]>>(width-1))*radix;states[n+1]&=~clear;
  Z f=flags(states[n+1])|done[n+1];int count=mpz_popcount(f.get_mpz_t());
  word.push_back(c);pos[c]|=1ULL<<n;if(!dfs(max(k,c+1),P-count,X,Y,pos))return false;pos[c]=same;word.pop_back();
 }memo[n].insert(move(key));memonodes++;return true;}
int main(int argc,char**argv){B=atoi(argv[1]);L=atoi(argv[2]);K=atoi(argv[3]);Hcap=atoi(argv[4]);auto t=chrono::steady_clock::now();build();memo.resize(N+1);if(N>=64)return 2;array<U,4>pos{};bool z=dfs(0,0,0,0,pos);cout<<"B "<<B<<" L "<<L<<" K "<<K<<" result "<<z<<" bits "<<P*width<<" nodes "<<nodes<<" pruned "<<pruned<<" leaves "<<leaves<<" memoHits "<<memohits<<" memoNodes "<<memonodes<<" cachehits "<<hits<<" cachemiss "<<miss<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return !z;}
