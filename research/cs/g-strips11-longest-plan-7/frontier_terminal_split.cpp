// Exact coverage transfer from an existing full-goal DFS checkpoint to
// terminal-pair prefix checkpoints. Select each possible last coordinate,
// impose its terminal-edge OR requirement, relabel the omitted variable
// to the last slot, then canonicalize within the two specified sign classes.
#include<bits/stdc++.h>
using namespace std;
struct Row{uint16_t a;vector<uint16_t>cl;};
using State=vector<Row>;
int n,L,g,au;
vector<State> read(string fn){ifstream f(fn);int count;f>>n>>L>>g>>au>>count;if(!f||count<0)abort();vector<State>out(count,State(2*n));for(auto&s:out)for(auto&r:s){int a,k;f>>a>>k;r.a=a;r.cl.resize(k);for(auto&c:r.cl){int t;f>>t;c=t;}}if(!f)abort();return out;}
uint16_t truth(int u){uint16_t x=0;for(int i=0;i<n;i++)x|=1u<<(2*i+(u>>i&1));return x;}
bool addcl(Row&r,uint16_t m){m&=r.a;if(!m)return false;for(auto c:r.cl)if((c&m)==c)return true;vector<uint16_t>z;for(auto c:r.cl)if((c&m)!=m)z.push_back(c);z.push_back(m);sort(z.begin(),z.end());r.cl=move(z);return true;}
State transform(State const&s,vector<int>const&p){State z(2*n);auto lit=[&](int q){return 2*p[q/2]+q%2;};auto mapmask=[&](uint16_t a){uint16_t b=0;while(a){int x=__builtin_ctz((unsigned)a);a&=a-1;b|=1u<<lit(x);}return b;};for(int e=0;e<2*n;e++){auto&r=z[lit(e)];r.a=mapmask(s[e].a);for(auto c:s[e].cl)r.cl.push_back(mapmask(c));sort(r.cl.begin(),r.cl.end());}return z;}
struct Perm{array<int,14>lit;vector<uint16_t>mask;};
vector<Perm> perms(int h){vector<Perm>P;vector<int>p(n);iota(p.begin(),p.end(),0);do{if(p[n-1]!=n-1)continue;bool ok=true;for(int i=0;i<n-1;i++)if((i<h)!=(p[i]<h))ok=false;if(!ok)continue;Perm a;a.mask.resize(1<<(2*n));for(int e=0;e<2*n;e++)a.lit[e]=2*p[e/2]+e%2;for(int m=1;m<(1<<(2*n));m++){int k=__builtin_ctz((unsigned)m);a.mask[m]=a.mask[m&(m-1)]|(1u<<a.lit[k]);}P.push_back(move(a));}while(next_permutation(p.begin(),p.end()));return P;}
string key(State const&s,Perm const&p){array<int,14>inv{};for(int e=0;e<2*n;e++)inv[p.lit[e]]=e;string z;z.reserve(512);auto emit=[&](uint16_t c){z.push_back(c>>8);z.push_back(c&255);};for(int e=0;e<2*n;e++){auto&r=s[inv[e]];emit(p.mask[r.a]);z.push_back(r.cl.size());vector<uint16_t>c;for(auto a:r.cl)c.push_back(p.mask[a]);sort(c.begin(),c.end());for(auto x:c)emit(x);}return z;}
string canonical(State const&s,vector<Perm>const&P){string z;for(auto&p:P){auto q=key(s,p);if(z.empty()||q<z)z=move(q);}return z;}
int main(int argc,char**argv){
 if(argc!=3)return 1;auto start=chrono::steady_clock::now();auto S=read(argv[1]);if(L<2||n<2||n>7||__builtin_popcount((unsigned)g)%2!=L%2)abort();
 vector<vector<Perm>>P(n);for(int h=1;h<n;h++)P[h]=perms(h);
 vector<vector<State>>out(n);vector<unordered_map<string,int>>seen(n);long long feasible=0,blocked=0,zero=0,dup=0;
 for(int k=0;k<(int)S.size();k++)for(int i=0;i<n;i++){
  int src=g^(1<<i),e=2*i+(g>>i&1),h=__builtin_popcount((unsigned)(g&~(1<<i)));
  if(!h){zero++;continue;}uint16_t support=S[k][e].a&truth(src);if(!support){blocked++;continue;}
  State a=S[k];if(!addcl(a[e],support))abort();vector<int>p(n);p[i]=n-1;int one=0,z=h;
  for(int j=0;j<n;j++)if(j!=i)p[j]=(g>>j&1)?one++:z++;
  if(one!=h||z!=n-1)abort();auto mapped=transform(a,p);string c=canonical(mapped,P[h]);auto it=seen[h].find(c);
  feasible++;if(it!=seen[h].end()){dup++;continue;}int idx=out[h].size();seen[h].emplace(move(c),idx);out[h].push_back(move(mapped));
 }
 long long total=0;
 for(int h=1;h<n;h++)if(!out[h].empty()){
  int bits=(1<<h)-1,mask=(1<<(n-1))-1;int source=bits;if(__builtin_popcount((unsigned)bits)%2!=(L-1)%2)source|=1<<(n-1);
  int terminal=source^(1<<(n-1)),e=2*(n-1)+(terminal>>(n-1)&1);
  string file=string(argv[2])+"-h"+to_string(h)+".ckpt";if(ifstream(file).good())abort();ofstream f(file);f<<n<<" "<<L-1<<" "<<bits<<" "<<mask<<" "<<e<<" "<<au<<" "<<out[h].size()<<"\n";for(auto&s:out[h])for(auto&r:s){f<<r.a<<" "<<r.cl.size();for(auto c:r.cl)f<<" "<<c;f<<"\n";}if(!f)abort();total+=out[h].size();cout<<"h "<<h<<" states "<<out[h].size()<<" file "<<file<<endl;
 }
 cout<<"DONE input "<<S.size()<<" feasible terminal classes "<<feasible<<" blocked edge "<<blocked<<" zero goal "<<zero<<" duplicate "<<dup<<" output "<<total<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
