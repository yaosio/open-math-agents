#define main orig_main
#include "projected_free.cpp"
#undef main
#define main independent_main
#define canon independent_canon
#define Hash QueueHash
#include "verify_projected_scc.cpp"
#undef canon
#undef Hash
#undef main
struct Sym{array<int,4> p;int a;array<int,16> v;};
vector<Sym> group;
void mkgroup(){
 array<int,4>p{0,1,2,3};
 do{for(int a=0;a<16;a++){Sym s{p,a,{}};for(int i=0;i<16;i++){int x=a;for(int j=0;j<4;j++)if(i>>j&1)x^=1<<p[j];s.v[i]=x;}group.push_back(s);}}while(next_permutation(p.begin(),p.end()));
}
int transform(int P,const Sym&s){int Q=0;for(int i=0;i<16;i++)if(P>>i&1)Q|=1<<s.v[i];return Q;}
string canon(const string&w,const vector<Sym>&A){
 string best=w;int v=w[0]-'A';for(auto&s:A){if(s.v[v]>best[0]-'A')continue;string z=w;z[0]='A'+s.v[v];for(int i=1;i<(int)w.size();i++)z[i]='0'+s.p[w[i]-'0'];best=min(best,z);}return best;
}
struct SCC{
 vector<vector<int>> g,h;vector<int>c,ord;vector<char>v;vector<int>sz;
 SCC(int n):g(n),h(n),c(n,-1),v(n){}
 void add(int a,int b){g[a].push_back(b);h[b].push_back(a);}
 void dfs(int i){v[i]=1;for(int j:g[i])if(!v[j])dfs(j);ord.push_back(i);}
 void rdfs(int i,int q){c[i]=q;sz[q]++;for(int j:h[i])if(c[j]<0)rdfs(j,q);}
 void calc(){for(int i=0;i<(int)g.size();i++)if(!v[i])dfs(i);reverse(ord.begin(),ord.end());for(int i:ord)if(c[i]<0){sz.push_back(0);rdfs(i,sz.size()-1);}}
};
string normword(string w){array<char,4>m{};char k='0';for(char &c:w){if(!m[c-'0'])m[c-'0']=k++;c=m[c-'0'];}return w;}
string wordtype(string w){string a=normword(w);reverse(w.begin(),w.end());return min(a,normword(w));}
int run(int P,int N,int cap){
 vector<Sym>A;for(auto&s:group)if(transform(P,s)==P)A.push_back(s);
 set<string> forbidden;set<string>F0;for(int v=0;v<16;v++)if(P>>v&1)F0.insert(canon(string(1,'A'+v),A));vector<string>F(F0.begin(),F0.end());
 for(int n=1;n<=N;n++){
  unordered_set<string> prev(F.begin(),F.end());set<string>C;for(auto&w:F){
   int v=w[0]-'A';for(int i=1;i<(int)w.size();i++)v^=1<<(w[i]-'0');
   for(int a=0;a<4;a++)if(P>>(v^(1<<a))&1)C.insert(canon(w+char('0'+a),A));
  }
  vector<string>G;uint64_t overlap=0,tests=0,actual=0;unordered_map<string,bool> cache;
  for(auto&w:C){
   string z=w.substr(2);z.insert(z.begin(),char('A'+((w[0]-'A')^(1<<(w[1]-'0')))));
   if(!prev.count(canon(z,A)))continue;
   overlap++;
   int parity=0;for(int i=1;i<(int)w.size();i++)parity^=1<<(w[i]-'0');
   if(!parity){tests++;auto key=wordtype(w.substr(1));auto [it,newkey]=cache.emplace(key,false);if(newkey){actual++;it->second=ss(key);}if(it->second){string y=w.substr(1);for(auto&a:A){string z=y;for(char&c:z)c='0'+a.p[c-'0'];forbidden.insert(z);}continue;}}
   G.push_back(w);
  }
  unordered_map<string,int>m;vector<pair<int,int>>E;
  auto id=[&](const string&w){auto[it,r]=m.emplace(canon(w,A),m.size());return it->second;};
  for(auto&w:G){string z=w.substr(2);z.insert(z.begin(),char('A'+((w[0]-'A')^(1<<(w[1]-'0')))));E.emplace_back(id(w.substr(0,n)),id(z));}
  SCC sc(m.size());for(auto[a,b]:E)sc.add(a,b);sc.calc();F.clear();set<int>cs;int maxs=0;
  for(int i=0;i<(int)E.size();i++){auto[a,b]=E[i];if(sc.c[a]==sc.c[b]){F.push_back(G[i]);cs.insert(sc.c[a]);maxs=max(maxs,sc.sz[sc.c[a]]);}}
  if(n%5==0||F.empty()||F.size()>cap)cout<<"P "<<P<<" n "<<n<<" raw "<<G.size()<<" overlap "<<overlap<<" fullTests "<<tests<<" actual "<<actual<<" SCC "<<F.size()<<" comps "<<cs.size()<<" largest "<<maxs<<" sym "<<A.size()<<endl;
  if(F.empty()){ofstream out("/tmp/shuffle4-palette-"+to_string(P)+"-patterns.txt");for(auto&w:forbidden)out<<w<<"\n";cout<<"PATTERNS "<<P<<" "<<forbidden.size()<<endl;return n;}
  if(F.size()>cap)return -n;
 }
 return 0;
}
int main(int argc,char**argv){
 int k=atoi(argv[1]),N=atoi(argv[2]),cap=argc>3?atoi(argv[3]):100000;mkgroup();
 set<int>P;for(int m=0;m<65536;m++)if(__builtin_popcount((unsigned)m)==k){int q=m;for(auto&s:group)q=min(q,transform(m,s));P.insert(q);}
 cout<<"palette orbits "<<P.size()<<endl;
 if(argc>4){int mask=atoi(argv[4]);int q=mask;for(auto&s:group)q=min(q,transform(mask,s));P={q};}
 vector<int>ordered(P.begin(),P.end());
 auto edges=[](int m){int e=0;for(int v=0;v<16;v++)if(m>>v&1)for(int i=0;i<4;i++)if(m>>(v^(1<<i))&1)e++;return e/2;};
 sort(ordered.begin(),ordered.end(),[&](int a,int b){return pair(edges(a),a)<pair(edges(b),b);});
 int closed=0;for(int p:ordered){auto start=chrono::steady_clock::now();int s=run(p,N,cap);cout<<"RESULT "<<p<<" "<<s<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;closed+=s>0;}
 cout<<"TOTAL "<<closed<<" / "<<P.size()<<endl;
}
