#define main oldmain
#include "verify_projected_scc.cpp"
#undef main
struct Sym{array<int,4> p;array<int,16> v;};
vector<Sym> stabilizer(int P){vector<Sym>A;array<int,4>p{0,1,2,3};do{for(int a=0;a<16;a++){Sym s;s.p=p;int q=0;for(int v=0;v<16;v++){int z=a;for(int j=0;j<4;j++)if(v>>j&1)z^=1<<p[j];s.v[v]=z;if(P>>v&1)q|=1<<z;}if(q==P)A.push_back(s);}}while(next_permutation(p.begin(),p.end()));return A;}
string applysym(const string&w,const Sym&s){string z=w;z[0]='A'+s.v[w[0]-'A'];for(int i=1;i<(int)w.size();i++)z[i]='0'+s.p[w[i]-'0'];return z;}
pair<string,int> canonsym(const string&w,const vector<Sym>&A){string best=w;int j=0;for(int i=0;i<(int)A.size();i++){if(A[i].v[w[0]-'A']>best[0]-'A')continue;string z=applysym(w,A[i]);if(z<best){best=move(z);j=i;}}return {best,j};}
string normalword(string w){array<char,4>m{};char k='0';for(char&c:w){if(!m[c-'0'])m[c-'0']=k++;c=m[c-'0'];}return w;}
string wordtype(string w){string a=normalword(w);reverse(w.begin(),w.end());return min(a,normalword(w));}
struct E{int a,b;string w;};
int main(int argc,char**argv){
 int P=atoi(argv[1]),N=atoi(argv[2]),cap=argc>3?atoi(argv[3]):500000;
 auto A=stabilizer(P);
 // identity is the first symmetry (a=0, p=identity).
 set<string>ini;for(int v=0;v<16;v++)if(P>>v&1)ini.insert(canonsym(string(1,'A'+v),A).first);
 vector<string>F(ini.begin(),ini.end());
 auto start=chrono::steady_clock::now();
 for(int n=1;n<=N;n++){
  auto t=chrono::steady_clock::now();
  unordered_map<string,int>prev;prev.reserve(F.size()*2);for(int i=0;i<(int)F.size();i++)prev.emplace(F[i],i);
  vector<E>edges;unordered_map<string,bool>cache;unordered_set<string>dedup;
  uint64_t overlap=0,tests=0,actual=0;
  for(int i=0;i<(int)F.size();i++){
   const string&w=F[i];int mask=0,sm=0,par=0;for(int k=1;k<(int)w.size();k++){int a=w[k]-'0';par^=1<<a;mask|=1<<a;if(k>1)sm|=1<<a;}
   int end=(w[0]-'A')^par;
   string suf;int sym=-1;
   bool fast=(mask==15&&sm==15);
   if(fast){suf=w.substr(2);suf.insert(suf.begin(),char('A'+((w[0]-'A')^(1<<(w[1]-'0')))));auto[z,j]=canonsym(suf,A);suf=move(z);sym=j;}
   for(int a=0;a<4;a++)if(P>>(end^(1<<a))&1){
    string z=w+char('0'+a),q;
    if(fast)q=suf+char('0'+A[sym].p[a]);
    else{
     z=canonsym(z,A).first;
     if(!dedup.insert(z).second)continue;
     q=z.substr(2);q.insert(q.begin(),char('A'+((z[0]-'A')^(1<<(z[1]-'0')))));q=canonsym(q,A).first;
    }
    auto dit=prev.find(q);if(dit==prev.end())continue;overlap++;
    if((par^(1<<a))==0){tests++;string key=wordtype(z.substr(1));auto[it,newkey]=cache.emplace(key,false);if(newkey){actual++;it->second=ss(key);}if(it->second)continue;}
    // For small n after canonicalization, z's prefix is the same canonical w.
    if(z.compare(0,n,w)!=0){cerr<<"prefix symmetry fail"<<endl;return 2;}
    edges.push_back({i,dit->second,move(z)});
   }
  }
  int V=F.size();vector<vector<int>>g(V),r(V);for(auto&e:edges){g[e.a].push_back(e.b);r[e.b].push_back(e.a);}
  vector<char>seen(V);vector<int>order,comp(V,-1),sizes;order.reserve(V);
  for(int v=0;v<V;v++)if(!seen[v]){
   vector<pair<int,int>>stk{{v,0}};seen[v]=1;
   while(!stk.empty()){auto&[x,j]=stk.back();if(j<(int)g[x].size()){int y=g[x][j++];if(!seen[y]){seen[y]=1;stk.emplace_back(y,0);}}else{order.push_back(x);stk.pop_back();}}
  }
  reverse(order.begin(),order.end());
  for(int v:order)if(comp[v]<0){int c=sizes.size(),s=0;vector<int>stk{v};comp[v]=c;while(!stk.empty()){int x=stk.back();stk.pop_back();s++;for(int y:r[x])if(comp[y]<0){comp[y]=c;stk.push_back(y);}}sizes.push_back(s);}
  F.clear();set<int>cc;int largest=0;for(auto&e:edges)if(comp[e.a]==comp[e.b]){F.push_back(move(e.w));cc.insert(comp[e.a]);largest=max(largest,sizes[comp[e.a]]);}
  cout<<P<<" n "<<n<<" overlap "<<overlap<<" fullTests "<<tests<<" actual "<<actual<<" SCC "<<F.size()<<" comps "<<cc.size()<<" largest "<<largest<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
  if(F.empty()||F.size()>cap){cout<<"RESULT "<<P<<" "<<(F.empty()?n:-n)<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;break;}
  if(n%5==0&&argc>4){ofstream f(string(argv[4])+"-"+to_string(n)+".txt");for(auto&w:F)f<<w<<"\n";}
 }
}
