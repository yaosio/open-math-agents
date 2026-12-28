// Exact distance-quotient recurrence for MO194345. Requires GMP.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
#include <sys/resource.h>
using namespace std;
constexpr int MAX=24;
struct State{int k=0; int w[MAX]={}; int d[MAX][MAX]={};};
string encode(const State &s, const vector<int>& p){string o; o.reserve(1+s.k*(s.k+1)/2);o.push_back(char(s.k));for(int i:p)o.push_back(char(s.w[i]));for(int i=0;i<s.k;i++)for(int j=i+1;j<s.k;j++)o.push_back(char(s.d[p[i]][p[j]]));return o;}
string encode(const State&s){vector<int>p(s.k);iota(p.begin(),p.end(),0);return encode(s,p);}
State decode(const string&x){State s;s.k=static_cast<unsigned char>(x[0]);int a=1;for(int i=0;i<s.k;i++)s.w[i]=(unsigned char)x[a++];for(int i=0;i<s.k;i++)for(int j=i+1;j<s.k;j++)s.d[i][j]=s.d[j][i]=(unsigned char)x[a++];return s;}
struct Solver{
 int n,E,T,width,stride; unsigned long binom[MAX][MAX]={};
 uint64_t transitions=0,canon_calls=0,canon_hits=0; vector<unordered_map<string,mpz_class>> memo; unordered_map<string,string> ccache;
 Solver(int n):n(n),E(n*(n-1)/2),T(n*(n-1)*(n-2)/6),width(E+1),stride((T+(n%2)*E)/2+1),memo(n+1){for(int i=0;i<MAX;i++){binom[i][0]=binom[i][i]=1;for(int j=1;j<i;j++)binom[i][j]=binom[i-1][j-1]+binom[i-1][j];}}
 string canonical(const State&s){
  ++canon_calls;string raw=encode(s);if(s.k<=1)return raw;
  auto it=ccache.find(raw);if(it!=ccache.end()){++canon_hits;return it->second;}
  int k=s.k;vector<int>col(s.w,s.w+k),ncol(k),ord(k);iota(ord.begin(),ord.end(),0);
  // Initial multiplicity and refinement by distance-labelled neighbor colors.
  vector<vector<int>> sig(k);
  while(true){
   for(int i=0;i<k;i++){sig[i].clear();sig[i].push_back(col[i]*MAX);for(int j=0;j<k;j++)if(i!=j)sig[i].push_back(col[j]*MAX+s.d[i][j]);sort(sig[i].begin()+1,sig[i].end());}
   sort(ord.begin(),ord.end(),[&](int i,int j){return sig[i]<sig[j];});int c=0;
   for(int i=0;i<k;i++){if(i&&sig[ord[i]]!=sig[ord[i-1]])++c;ncol[ord[i]]=c;}
   vector<int>old=col;sort(old.begin(),old.end());int oc=unique(old.begin(),old.end())-old.begin();col=ncol;
   if(c+1==oc)break;
  }
  vector<pair<int,int>> groups;for(int i=0,j;i<k;i=j){j=i+1;while(j<k&&col[ord[i]]==col[ord[j]])j++;groups.push_back({i,j});sort(ord.begin()+i,ord.begin()+j);}
  string best;function<void(size_t)> walk=[&](size_t p){if(p==groups.size()){auto code=encode(s,ord);if(best.empty()||code<best)best=move(code);return;}auto [a,b]=groups[p];bool twins=true;int i=ord[a];for(int t=a+1;t<b&&twins;t++){int j=ord[t];for(int l=0;l<k;l++)if(l!=i&&l!=j&&s.d[i][l]!=s.d[j][l]){twins=false;break;}}
   if(twins){walk(p+1);return;}do{walk(p+1);}while(next_permutation(ord.begin()+a,ord.begin()+b));};walk(0);
  ccache.emplace(move(raw),best);return best;
 }
 static int phase(const State &s){int p=0;for(int i=0;i<s.k;i++)for(int j=i+1;j<s.k;j++)p^=(s.w[i]*s.w[j]*s.d[i][j])&1;return p;}
 const mpz_class& partial(const string& key,int b){
  auto &m=memo[b];auto it=m.find(key);if(it!=m.end())return it->second;
  if(b<=1)return m.emplace(key,1).first->second;
  State s=decode(key);int k=s.k,c=n-b,a=0,ph=phase(s);for(int i=1;i<k;i++)if(s.w[i]<s.w[a])a=i;
  int cnt[MAX],h[MAX];for(int i=0;i<k;i++)cnt[i]=s.w[i]-(i==a);
  mpz_class total=0,tmp,scaled;
  function<void(int,int,int,unsigned long)> choose=[&](int i,int cmp,int shift,unsigned long mult){
   if(i==k){
    State next;int p[MAX],sign[MAX];for(int j=0;j<k;j++){if(cnt[j]-h[j]){int l=next.k++;p[l]=j;sign[l]=0;next.w[l]=cnt[j]-h[j];}if(h[j]){int l=next.k++;p[l]=j;sign[l]=1;next.w[l]=h[j];}}
    for(int u=0;u<next.k;u++)for(int v=u+1;v<next.k;v++)next.d[u][v]=next.d[v][u]=s.d[p[u]][p[v]]+(sign[u]!=sign[v]);
    string canonical_key=canonical(next);const mpz_class &prev=partial(canonical_key,b-1);
    int hsum=accumulate(h,h+k,0),odd=shift-hsum*stride,prevph=phase(next);
    mpz_mul_ui(scaled.get_mpz_t(),prev.get_mpz_t(),mult);
    auto add=[&](int e,int t){int v=t+(n%2)*e+prevph-ph;if(v<0||v%2)throw runtime_error("parity mismatch");int ix=e*stride+v/2;mpz_mul_2exp(tmp.get_mpz_t(),scaled.get_mpz_t(),(mp_bitcnt_t)width*ix);mpz_add(total.get_mpz_t(),total.get_mpz_t(),tmp.get_mpz_t());};
    add(hsum,odd);if(cmp)add(b-1-hsum,(b-1)*c-odd);
    ++transitions;return;
   }
   int m=cnt[i],d=s.d[i][a];for(int l=0;l<=m;l++){if(!cmp&&l>m-l)break;h[i]=l;choose(i+1,cmp||l<m-l,shift+l*stride+(m-l)*d+l*(c-d),mult*binom[m][l]);}
  };choose(0,0,0,1);
  return m.emplace(key,move(total)).first->second;
 }
 void run(){State root;root.k=1;root.w[0]=n;mpz_class q=partial(encode(root),n),sum=0,v;uint64_t states=0;cerr<<"states";for(int b=1;b<=n;b++){cerr<<" "<<b<<":"<<memo[b].size();states+=memo[b].size();}cerr<<" total="<<states<<" transitions="<<transitions<<" canon_calls="<<canon_calls<<" hits="<<canon_hits<<" cached="<<ccache.size()<<"\n";
  cout<<"edges,odd_triples,labelled_graphs\n";for(int e=0;e<=E;e++)for(int u=0;u<stride;u++){int t=2*u-(n%2)*e;mpz_fdiv_r_2exp(v.get_mpz_t(),q.get_mpz_t(),width);if(v!=0){if(t<0||t>T)throw runtime_error("t out of bounds");cout<<e<<","<<t<<","<<v<<"\n";sum+=v;}mpz_fdiv_q_2exp(q.get_mpz_t(),q.get_mpz_t(),width);}mpz_class want=1;want<<=E;if(q!=0||sum!=want)throw runtime_error("total mismatch");
 }
};
int main(int argc,char**argv){int n=argc>1?stoi(argv[1]):10;if(n<1||n>=MAX){cerr<<"n must be 1..23\n";return 1;}auto start=chrono::steady_clock::now();Solver(n).run();struct rusage ru{};getrusage(RUSAGE_SELF,&ru);cerr<<"elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"s peak_RSS_KiB="<<ru.ru_maxrss<<"\n";}
