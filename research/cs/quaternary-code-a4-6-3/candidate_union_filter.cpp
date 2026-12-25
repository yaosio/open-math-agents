#include<bits/stdc++.h>
using namespace std;
struct M{uint64_t a=0,b=0;bool operator==(M const&o)const{return a==o.a&&b==o.b;}};
struct H{size_t operator()(M const&m)const{return m.a^(m.b*0x9e3779b97f4a7c15ULL);}};
void setbit(M&m,int i){if(i<64)m.a|=1ULL<<i;else m.b|=1ULL<<(i-64);}
int pop(M m){return __builtin_popcountll(m.a)+__builtin_popcountll(m.b);}
M difference(M a,M b){return {a.a&~b.a,a.b&~b.b};}
M merge(M a,M b){return {a.a|b.a,a.b|b.b};}
bool has(M m,int i){return i<64?m.a>>i&1:m.b>>(i-64)&1;}
int dist(int a,int b){unsigned x=a^b;return __builtin_popcount((x|(x>>1))&0x5555);}
struct P{M B;vector<int>ids,W;bool live=true;};
int main(int ac,char**av){ifstream f(av[1]);int n,d,m,K;f>>n>>d>>m>>K;int R=atoi(av[3]);long long cap=atoll(av[4]);assert(m<=128&&R<=8);string l;getline(f,l);getline(f,l);string base=l;vector<P>A;unordered_map<M,int,H>I;int NW=0;while(getline(f,l)){istringstream s(l);int w,j;if(!(s>>w))continue;M b;vector<int>v;while(s>>j){setbit(b,j);v.push_back(j);}auto[it,ins]=I.emplace(b,A.size());if(ins){P p;p.B=b;p.ids=v;sort(p.ids.begin(),p.ids.end());A.push_back(p);}A[it->second].W.push_back(w);NW++;}
ifstream g(av[2]);int G,z;g>>G>>z;assert(z==m);vector<vector<int>>Sym(G,vector<int>(m));for(auto&v:Sym)for(int&i:v)g>>i;vector<int>rep(A.size(),-1);vector<vector<int>>orb(A.size());int reps=0;
for(int p=0;p<(int)A.size();p++)if(rep[p]<0){set<int>O;for(auto&g:Sym){M b;for(int r:A[p].ids)setbit(b,g[r]);auto it=I.find(b);assert(it!=I.end());O.insert(it->second);}assert(O.count(p));for(int q:O){assert(rep[q]<0||rep[q]==p);rep[q]=p;orb[p].push_back(q);}reps++;}
auto t=chrono::steady_clock::now();cout<<"patterns "<<A.size()<<" reps "<<reps<<" maximum missing "<<R<<endl;
int removed=0,rw=0;long long tested=0,scans=0,tests=0,boundPrune=0,dfsNodes=0,capped=0;int scale=1;for(int i=1;i<=R;i++)scale=lcm(scale,i);
auto compat=[&](int p,int q){if(p==q)return true;tests++;for(int x:A[p].W)for(int y:A[q].W)if(x!=y&&dist(x,y)>=d)return true;return false;};
for(int round=0;round<100;round++){int bef=removed;
 for(int p=0;p<(int)A.size();p++)if(rep[p]==p&&A[p].live){
  int sz=A[p].ids.size(),r=K-sz;if(r>R)continue;tested++;auto u=A[p].B;unordered_map<M,int,H>W;int basec=0;
  for(int q=0;q<(int)A.size();q++)if(A[q].live){scans++;M v=difference(A[q].B,u);if(pop(v)>r||!compat(p,q))continue;int c=A[q].W.size();if(!pop(v))basec+=c;else W[v]+=c;}
  bool ok=basec>sz;
  if(!ok){
   // If a missing blocker participates in <=1 weighted eligible word,
   // deleting it cannot increase capacity-minus-deletion-size. Remove
   // its incident masks. Repeat to a fixed point, for a minimal extension.
   int deg[128]{};for(auto[v,c]:W)for(int j=0;j<m;j++)if(has(v,j))deg[j]+=c;
   bool change=true;while(change){change=false;for(auto it=W.begin();it!=W.end();){bool bad=false;for(int j=0;j<m;j++)if(has(it->first,j)&&deg[j]<=1){bad=true;break;}if(!bad){++it;continue;}for(int j=0;j<m;j++)if(has(it->first,j))deg[j]-=it->second;it=W.erase(it);change=true;}}
   // Distribute each unit of candidate weight equally over its missing
   // blockers. A selected mask's entire weight is counted; unselected
   // masks can only increase this upper bound. Integer scale exact.
   vector<pair<int,int>>V;int pot[128]{};
   for(auto[v,c]:W){int value=scale*c/pop(v);for(int j=0;j<m;j++)if(has(v,j))pot[j]+=value;}
   for(int j=0;j<m;j++)if(deg[j]>0)V.push_back({pot[j]-scale,j});
   sort(V.rbegin(),V.rend());long long local=0;int need=(sz-basec)*scale;
   auto rec=[&](auto&&self,int start,int k,int potSum,M mask,vector<int>&ids)->bool{
    if(++local>cap)return true; // inconclusive means KEEP candidate
    int ub=potSum;for(int i=start;i<(int)V.size()&&i<start+r-k;i++)if(V[i].first>0)ub+=V[i].first;
    if(ub<=need){boundPrune++;return false;}
    int val=basec;M q;unsigned prev=0;for(unsigned j=1;j<(1u<<k);j++){unsigned gray=j^(j>>1);int a=ids[__builtin_ctz(gray^prev)];if(a<64)q.a^=1ULL<<a;else q.b^=1ULL<<(a-64);prev=gray;auto it=W.find(q);if(it!=W.end())val+=it->second;}
    if(val>sz+k)return true;if(k==r)return false;
    for(int i=start;i<(int)V.size();i++){auto [v,j]=V[i];M z=mask;setbit(z,j);ids.push_back(j);if(self(self,i+1,k+1,potSum+v,z,ids))return true;ids.pop_back();}
    return false;
   };
   vector<int>ids;ok=rec(rec,0,0,0,M{},ids);dfsNodes+=local;if(local>cap)capped++;
  }
  if(!ok)for(int q:orb[p]){A[q].live=false;removed++;rw+=A[q].W.size();}
 }
 cout<<"round "<<round<<" removed total "<<removed<<" words "<<rw<<" tested reps "<<tested<<" capped "<<capped<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 if(removed==bef)break;
}
cout<<"safe necessary peel "<<removed<<" patterns "<<rw<<" words remain "<<NW-rw<<" scans "<<scans<<" compat tests "<<tests<<" bound prunes "<<boundPrune<<" dfs "<<dfsNodes<<" capped "<<capped<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
if(ac>5){ofstream o(av[5]);o<<n<<" "<<d<<" "<<m<<" "<<K<<"\n"<<base<<"\n";for(auto&a:A)if(a.live)for(int w:a.W){o<<w;for(int v:a.ids)o<<" "<<v;o<<"\n";}}
}
