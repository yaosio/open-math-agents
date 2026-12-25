#include<bits/stdc++.h>
using namespace std;

int words=8;
struct M{array<uint64_t,8>a{};bool operator==(M const&o)const{for(int i=0;i<words;i++)if(a[i]!=o.a[i])return false;return true;}};
struct H{size_t operator()(M const&m)const{size_t h=0;for(int i=0;i<words;i++)h^=m.a[i]+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;}};
void setbit(M&m,int i){m.a[i/64]|=1ULL<<(i%64);}
int cnt(M m){int n=0;for(int i=0;i<words;i++)n+=__builtin_popcountll(m.a[i]);return n;}
M uni(M a,M b){for(int i=0;i<words;i++)a.a[i]|=b.a[i];return a;}
int dist(int a,int b){unsigned x=a^b;return __builtin_popcount((x|(x>>1))&0x5555);}
struct P{M B;vector<int>ids,W,slots,wit;bool live=true;};
int main(int ac,char**av){ifstream f(av[1]);int n,d,m,orig;f>>n>>d>>m>>orig;int K=atoi(av[2]);assert(m<=512);words=(m+63)/64;string l;getline(f,l);getline(f,l);string base=l;vector<P>A;unordered_map<M,int,H>I;vector<vector<int>>loc(m);int NW=0;while(getline(f,l)){istringstream s(l);int w,j;if(!(s>>w))continue;M b;vector<int>v;while(s>>j){setbit(b,j);v.push_back(j);}if((int)v.size()>K)continue;auto[it,ins]=I.emplace(b,A.size());if(ins){P p;p.B=b;p.ids=v;A.push_back(p);for(int r:v)loc[r].push_back(it->second);}A[it->second].W.push_back(w);A[it->second].slots.push_back(NW++);}

 ifstream g(av[3]);int G,z;g>>G>>z;assert(z==m);vector<vector<int>>Sym(G,vector<int>(m));for(auto&v:Sym)for(int&i:v)g>>i;
 vector<int>rep(A.size(),-1);vector<vector<int>>orb(A.size());int reps=0;
 for(int p=0;p<(int)A.size();p++)if(rep[p]<0){set<int>O;for(auto&g:Sym){M b;for(int r:A[p].ids)setbit(b,g[r]);auto it=I.find(b);assert(it!=I.end());O.insert(it->second);}assert(O.count(p));for(int q:O){assert(rep[q]<0||rep[q]==p);rep[q]=p;orb[p].push_back(q);}reps++;}
 cout<<"pattern orbit representatives "<<reps<<endl;
for(auto&v:loc)sort(v.begin(),v.end(),[&](int a,int b){return A[a].ids.size()<A[b].ids.size();});
auto t=chrono::steady_clock::now();long long scans=0,tests=0,peeled=0,pw=0,matchCalls=0;vector<vector<int>>watch(A.size());deque<int>Q;vector<bool>pending(A.size(),false);
for(int p=0;p<(int)A.size();p++)if(rep[p]==p){Q.push_back(p);pending[p]=true;}
auto has=[&](int p,int q){tests++;for(int a:A[p].W)for(int b:A[q].W)if(a!=b&&dist(a,b)>=d)return true;return false;};
vector<int>epoch(NW),match(NW),seen(NW),cp(A.size());vector<uint8_t>valid(A.size());int stamp=0,es=0;
while(!Q.empty()){
 int p=Q.front();Q.pop_front();pending[p]=false;if(!A[p].live)continue;
 if(!A[p].wit.empty()&&all_of(A[p].wit.begin(),A[p].wit.end(),[&](int q){return A[rep[q]].live;}))continue;
 ++es;matchCalls++;vector<int>order=A[p].ids;sort(order.begin(),order.end(),[&](int a,int b){return loc[a].size()<loc[b].size();});vector<int>chosen(m,-1);
 auto aug=[&](auto&&self,int r)->bool{
  for(int q:loc[r]){scans++;if(!A[rep[q]].live)continue;
   if(cp[q]!=es){cp[q]=es;valid[q]=cnt(uni(A[p].B,A[q].B))<=K&&has(p,q);}
   if(!valid[q])continue;
   int end=A[q].slots.size()-(q==p);
   for(int z=0;z<end;z++){int x=A[q].slots[z];if(seen[x]==stamp)continue;seen[x]=stamp;
    if(epoch[x]!=es||self(self,match[x])){epoch[x]=es;match[x]=r;chosen[r]=q;return true;}}
  }return false;
 };
 bool ok=true;for(int r:order){stamp++;if(!aug(aug,r)){ok=false;break;}}
 if(ok){A[p].wit.clear();for(int r:order){int q=chosen[r];assert(q>=0);A[p].wit.push_back(q);watch[rep[q]].push_back(p);}continue;}
 for(int q:orb[p]){A[q].live=false;peeled++;pw+=A[q].W.size();}for(int q:watch[p])if(A[q].live&&!pending[q]){pending[q]=true;Q.push_back(q);}watch[p].clear();
}
long long total=0;for(auto&a:A)total+=a.W.size();cout<<"K "<<K<<" patterns "<<A.size()<<" words "<<total<<" peeled patterns "<<peeled<<" words "<<pw<<" live "<<A.size()-peeled<<" match calls "<<matchCalls<<" scans "<<scans<<" pair tests "<<tests<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;

if(ac>4){ofstream o(av[4]);o<<n<<" "<<d<<" "<<m<<" "<<K<<"\n"<<base<<"\n";for(auto&a:A)if(a.live)for(int w:a.W){o<<w;for(int v:a.ids)o<<" "<<v;o<<"\n";}}
}
