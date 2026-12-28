// Exact distance-quotient recurrence for MO194345. Requires GMP.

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
#include <variant>
#include <sys/resource.h>
#include <stdexcept>
using namespace std;
constexpr int MAX=24;
struct State{int k=0; int w[MAX]={}; int d[MAX][MAX]={};};
string encode(const State &s, const vector<int>& p){string o; o.reserve(1+s.k*(s.k+1)/2);o.push_back(char(s.k));for(int i:p)o.push_back(char(s.w[i]));for(int i=0;i<s.k;i++)for(int j=i+1;j<s.k;j++)o.push_back(char(s.d[p[i]][p[j]]));return o;}
string encode(const State&s){vector<int>p(s.k);iota(p.begin(),p.end(),0);return encode(s,p);}
State decode(const string&x){State s;s.k=static_cast<unsigned char>(x[0]);int a=1;for(int i=0;i<s.k;i++)s.w[i]=(unsigned char)x[a++];for(int i=0;i<s.k;i++)for(int j=i+1;j<s.k;j++)s.d[i][j]=s.d[j][i]=(unsigned char)x[a++];return s;}
using U128=unsigned __int128;
string decimal(U128 x){if(!x)return "0";string s;while(x){s.push_back('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
struct Row{int lo=0,hi=-1,off=0;};
struct Poly{
 int E=0,T=0,ph=0;vector<Row> rows;
 variant<vector<uint8_t>,vector<uint16_t>,vector<uint32_t>,vector<uint64_t>,vector<U128>> data;
 Poly()=default;
 Poly(const State&s,int b,int n){
  E=b*(b-1)/2;int c=n-b,I=b*(b-1)*(b-2)/6;T=I+E*c;
  vector<int> delta;delta.reserve(E);int D=0;
  for(int i=0;i<s.k;i++)for(int j=i;j<s.k;j++){int m=i==j?s.w[i]*(s.w[i]-1)/2:s.w[i]*s.w[j];for(int a=0;a<m;a++){D+=s.d[i][j];delta.push_back(c-2*s.d[i][j]);}}
  if((int)delta.size()!=E)throw runtime_error("bad multiplicity");
  ph=D&1;sort(delta.begin(),delta.end());
  int lo=D,hi=D+I,off=0;for(int e=0;e<=E/2;e++){int parity=((n%2)*e+ph)&1;int l=lo+((lo&1)!=parity),h=hi-((hi&1)!=parity);if(l<0||h>T)throw runtime_error("bad range");rows.push_back({l,h,off});if(h>=l)off+=(h-l)/2+1;if(e<E/2){lo+=delta[e];hi+=delta[E-1-e];}}
  if(E<8)data=vector<uint8_t>(off);else if(E<16)data=vector<uint16_t>(off);else if(E<32)data=vector<uint32_t>(off);else if(E<64)data=vector<uint64_t>(off);else if(E<128)data=vector<U128>(off);else throw runtime_error("too many vertices for U128");
 }
 U128 get(int e,int t)const{if(e>E/2){e=E-e;t=T-t;}const Row&r=rows[e];if(t<r.lo||t>r.hi||(t-r.lo)%2)return 0;return visit([&](auto const&v)->U128{return v[r.off+(t-r.lo)/2];},data);}
 size_t bytes()const{return visit([](auto const&v){return v.size()*sizeof(typename decay_t<decltype(v)>::value_type);},data);}
 void add(const Poly& prev,int ae,int at,unsigned long mult){
  if(ae>E/2)return;
  visit([&](auto&dst,auto const&src){
   using Dst=typename decay_t<decltype(dst)>::value_type;
   auto row=[&](int pe,int shiftt,bool mirror,const Row& rr){int e=ae+pe;if(e>E/2)return;const Row&dr=rows[e];if(rr.hi<rr.lo)return;
    int t0=shiftt+(mirror?prev.T-rr.hi:rr.lo),t1=shiftt+(mirror?prev.T-rr.lo:rr.hi);
    // The bounds are necessary arithmetic bounds for every choice; individual zero
    // coefficients can have a wider envelope, so only nonzero out-of-range fails.
    int len=(rr.hi-rr.lo)/2+1;
    if(t0>=dr.lo&&t1<=dr.hi&&(t0-dr.lo)%2==0){int dstidx=dr.off+(t0-dr.lo)/2,srcidx=rr.off+(mirror?len-1:0);int inc=mirror?-1:1;
      for(int j=0;j<len;j++,srcidx+=inc)dst[dstidx+j]+=Dst(src[srcidx])*Dst(mult);
    }else{for(int j=0;j<len;j++){U128 val=src[rr.off+j];if(val){int t=shiftt+(mirror?prev.T-(rr.lo+2*j):rr.lo+2*j);if(t<dr.lo||t>dr.hi||(t-dr.lo)%2)throw runtime_error("nonzero coefficient outside parity/range");dst[dr.off+(t-dr.lo)/2]+=Dst(val*mult);}}}
   };
   for(int e=0;e<(int)prev.rows.size();e++){const Row&r=prev.rows[e];row(e,at,false,r);if(e*2<prev.E)row(prev.E-e,at,true,r);}
  },data,prev.data);
 }
};
struct Solver{
 int n,E,T,width,stride; unsigned long binom[MAX][MAX]={};
 uint64_t transitions=0,canon_calls=0,canon_hits=0; vector<unordered_map<string,Poly>> memo; unordered_map<string,string> ccache;
 Solver(int n):n(n),E(n*(n-1)/2),T(n*(n-1)*(n-2)/6),width(E+1),stride(T+1),memo(n+1){for(int i=0;i<MAX;i++){binom[i][0]=binom[i][i]=1;for(int j=1;j<i;j++)binom[i][j]=binom[i-1][j-1]+binom[i-1][j];}}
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
  if(ccache.size()<500000)ccache.emplace(move(raw),best);return best;
 }
 const Poly& partial(const string& key,int b){
  auto &m=memo[b];auto it=m.find(key);if(it!=m.end())return it->second;
  State s=decode(key);Poly total(s,b,n);
  if(b<=1){get<vector<uint8_t>>(total.data)[0]=1;return m.emplace(key,move(total)).first->second;}
  int k=s.k,c=n-b,a=0;for(int i=1;i<k;i++)if(s.w[i]<s.w[a])a=i;
  int cnt[MAX],h[MAX];for(int i=0;i<k;i++)cnt[i]=s.w[i]-(i==a);
  function<void(int,int,int,int,unsigned long)> choose=[&](int i,int cmp,int edges,int odd,unsigned long mult){
   if(i==k){
    State next;int p[MAX],sign[MAX];for(int j=0;j<k;j++){if(cnt[j]-h[j]){int l=next.k++;p[l]=j;sign[l]=0;next.w[l]=cnt[j]-h[j];}if(h[j]){int l=next.k++;p[l]=j;sign[l]=1;next.w[l]=h[j];}}
    for(int u=0;u<next.k;u++)for(int v=u+1;v<next.k;v++)next.d[u][v]=next.d[v][u]=s.d[p[u]][p[v]]+(sign[u]!=sign[v]);
    string canonical_key=canonical(next);const Poly& prev=partial(canonical_key,b-1);
    total.add(prev,edges,odd,mult);if(cmp)total.add(prev,b-1-edges,(b-1)*c-odd,mult);
    ++transitions;return;
   }
   int m=cnt[i],d=s.d[i][a];for(int l=0;l<=m;l++){if(!cmp&&l>m-l)break;h[i]=l;choose(i+1,cmp||l<m-l,edges+l,odd+(m-l)*d+l*(c-d),mult*binom[m][l]);}
  };choose(0,0,0,0,1);
  return m.emplace(key,move(total)).first->second;
 }
 void run(){State root;root.k=1;root.w[0]=n;const Poly&q=partial(encode(root),n);U128 sum=0;uint64_t states=0,bytes=0;cerr<<"states";for(int b=1;b<=n;b++){cerr<<" "<<b<<":"<<memo[b].size();states+=memo[b].size();for(auto&[key,p]:memo[b])bytes+=p.bytes();}cerr<<" total="<<states<<" transitions="<<transitions<<" cached="<<ccache.size()<<" coefficient_bytes="<<bytes<<"\n";
  cout<<"edges,odd_triples,labelled_graphs\n";for(int e=0;e<=E;e++)for(int t=0;t<=T;t++){U128 v=q.get(e,t);if(v){cout<<e<<","<<t<<","<<decimal(v)<<"\n";sum+=v;}}if(sum!=(U128(1)<<E))throw runtime_error("total mismatch");
 }
};
int main(int argc,char**argv){int n=argc>1?stoi(argv[1]):10;if(n<1||n>16){cerr<<"n must be 1..16\n";return 1;}auto start=chrono::steady_clock::now();Solver(n).run();struct rusage ru{};getrusage(RUSAGE_SELF,&ru);cerr<<"elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"s peak_RSS_KiB="<<ru.ru_maxrss<<"\n";}
