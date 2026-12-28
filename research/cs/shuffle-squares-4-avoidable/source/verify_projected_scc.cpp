// Independent replay: layer-by-layer two-ended queue meet; Tarjan SCC;
// literal relabeling via four permutations, all extensions then deduplicate.
#include <bits/stdc++.h>
using namespace std;
using U=__uint128_t;
struct Q{U value;int n;bool operator==(const Q&b)const{return value==b.value&&n==b.n;}};
struct Hash{size_t operator()(const Q&q)const{return (uint64_t)q.value*0x9e3779b97f4a7c15ULL ^ ((uint64_t)(q.value>>64)*0xc2b2ae3d27d4eb4fULL) ^ q.n*74521;}};
using Pool=unordered_set<Q,Hash>;
Q reverseq(Q q){U r=0;int n=q.n;while(n--){r=(r<<2)|(q.value&3);q.value>>=2;}return {r,q.n};}
Pool half(const string&w,int m){
 int n=w.size();vector<array<int,4>> next(n+1);next[n].fill(n);for(int i=n-1;i>=0;i--){next[i]=next[i+1];next[i][w[i]-'0']=i;}
 auto fits=[&](Q q,int i){for(int j=0;j<q.n;j++){if(i>=n)return false;int k=next[i][q.value&3];if(k==n)return false;i=k+1;q.value>>=2;}return true;};
 Pool p{{0,0}},t;
 for(int i=0;i<m;i++){
  t.clear();int c=w[i]-'0';
  for(auto q:p){
   if(q.n&&int(q.value&3)==c){Q z{q.value>>2,q.n-1};if(fits(z,i+1))t.insert(z);}
   if(q.n<n-i-1&&q.n<64){Q z{q.value|(U(c)<<(2*q.n)),q.n+1};if(fits(z,i+1))t.insert(z);}
  }
  p.swap(t);if(p.empty())break;
 }
 return p;
}
bool ss(string w){int n=w.size();auto a=half(w,n/2);if(a.empty())return false;reverse(w.begin(),w.end());auto b=half(w,n-n/2);for(auto q:b)if(a.count(reverseq(q)))return true;return false;}
bool free_extension(const string&s){
 int p=0;for(int i=(int)s.size()-1;i>=0;i--){p^=1<<(s[i]-'0');if(!p&&ss(s.substr(i)))return false;}return true;
}
bool projection_extension(const string&s){
 string x=s;for(char&c:x)if(c=='3')c='2';
 int n=x.size();for(int k=1;2*k<=n;k++)if(x.compare(n-2*k,k,x,n-k,k)==0)return false;return true;
}
string canon(string s){string best=s;for(int a=0;a<2;a++)for(int b=0;b<2;b++){string z=s;for(char&c:z)c=(c<'2')?char('0'+((c-'0')^a)):char('2'+((c-'2')^b));best=min(best,z);}return best;}
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):88;vector<string> F{""};for(int n=1;n<=N;n++){
  set<string>cand;for(auto&w:F)for(char c='0';c<='3';c++)cand.insert(canon(w+c));
  vector<string>G;for(auto&w:cand)if(projection_extension(w)&&free_extension(w))G.push_back(w);
  map<string,int>ids;vector<pair<int,int>>E;auto id=[&](const string&w){auto[it,r]=ids.emplace(w,ids.size());return it->second;};
  for(auto&w:G)E.emplace_back(id(canon(w.substr(0,n-1))),id(canon(w.substr(1))));
  int V=ids.size();vector<vector<int>> adj(V);for(auto [a,b]:E)adj[a].push_back(b);
  vector<int>disc(V,-1),low(V),comp(V,-1),stk;vector<bool>on(V);int tick=0,nc=0;
  function<void(int)>dfs=[&](int u){disc[u]=low[u]=tick++;stk.push_back(u);on[u]=true;for(int v:adj[u]){
    if(disc[v]<0){dfs(v);low[u]=min(low[u],low[v]);}else if(on[v])low[u]=min(low[u],disc[v]);
   }if(low[u]==disc[u]){for(;;){int v=stk.back();stk.pop_back();on[v]=false;comp[v]=nc;if(v==u)break;}nc++;}};
  for(int i=0;i<V;i++)if(disc[i]<0)dfs(i);
  F.clear();for(int i=0;i<(int)E.size();i++)if(comp[E[i].first]==comp[E[i].second])F.push_back(G[i]);
  cout<<n<<" raw "<<G.size()<<" SCC "<<F.size()<<endl;
  ifstream check("/tmp/shuffle4-proj-scc-"+to_string(n)+".txt");if(check){vector<string>other;string w;while(check>>w)other.push_back(w);sort(other.begin(),other.end());if(other!=F){cerr<<"CHECKPOINT MISMATCH "<<n<<endl;return 2;}}
  if(F.empty()){cout<<"INDEPENDENT EMPTY "<<n<<endl;return 0;}
 }
}
