#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;using Key=array<int,7>;using Mask=array<int,4>;using Z=uint64_t;
vector<pair<int,int>> pairs(int k){vector<pair<int,int>>z;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)z.push_back({i,j});return z;}
int eq(const vector<int>&v){int m=0,i=0;for(auto[a,b]:pairs(v.size())){if(v[a]==v[b])m|=1<<i;i++;}return m;}
Key key(const vector<vector<int>>&p,const vector<int>&s){Key q;for(int i=0;i<3;i++)q[i]=eq(p[i]);for(int i=0;i<4;i++)q[i+3]=s[i];sort(q.begin(),q.begin()+3);sort(q.begin()+3,q.end());return q;}
pair<vector<vector<int>>,vector<int>> unpack(Z z,int k){int sw=k>=5?6:5,pw=k==6?10:(k==5?8:7);vector<int>s(4);for(int i=3;i>=0;i--){s[i]=z&((1<<sw)-1);z>>=sw;}vector<vector<int>>p(3,vector<int>(k));for(int i=2;i>=0;i--){int a=z&((1<<pw)-1);z>>=pw;for(int j=k-1;j>=0;j--){p[i][j]=a%3;a/=3;}}return {p,s};}
set<Key> orbit(const vector<vector<int>>&p,const vector<int>&s){int k=p[0].size();vector<int>ix(k);for(int i=0;i<k;i++)ix[i]=i;set<Key>out;do{vector<vector<int>>q(3,vector<int>(k));vector<int>t(4);for(int i=0;i<3;i++)for(int j=0;j<k;j++)q[i][j]=p[i][ix[j]];for(int i=0;i<4;i++)for(int j=0;j<k;j++)if(s[i]>>ix[j]&1)t[i]|=1<<j;out.insert(key(q,t));}while(next_permutation(ix.begin(),ix.end()));return out;}
int main(){
 auto tic=chrono::steady_clock::now();set<Key>small[6];for(int k=3;k<=5;k++){ifstream in("/tmp/a373-local-atlas-"+to_string(k)+".txt");Z z;while(in>>z){auto[p,s]=unpack(z,k);auto o=orbit(p,s);small[k].insert(o.begin(),o.end());}}
 const int k=6,e=15;auto E=pairs(k);
 auto minimal=[&](const vector<vector<int>>&p,const vector<int>&s){
  for(auto[a,b]:E){int d=0;for(auto&v:p)d+=v[a]!=v[b];for(int m:s)d+=((m>>a)&1)||((m>>b)&1);if(d<3)return false;}
  for(int mask=1;mask<63;mask++){int r=__builtin_popcount((unsigned)mask);if(r<3||r>5)continue;
   vector<vector<int>>q(3);vector<int>t(4);for(int i=0;i<3;i++)for(int j=0;j<k;j++)if(mask>>j&1)q[i].push_back(p[i][j]);for(int i=0;i<4;i++){int j0=0;for(int j=0;j<k;j++)if(mask>>j&1){if(s[i]>>j&1)t[i]|=1<<j0;j0++;}}
   if(small[r].count(key(q,t)))return false;
  }return true;
 };
 // Prefix columns from literal 3^6 choices, equality partition indexing.
 map<int,vector<int>>rep;for(int x=0;x<729;x++){int y=x;vector<int>p(k);for(auto&a:p){a=y%3;y/=3;}rep.emplace(eq(p),p);}
 vector<vector<int>>P;map<int,int>partid;for(auto &[m,p]:rep){partid[m]=P.size();P.push_back(p);}vector<array<int,3>>prefix;vector<array<int,15>>preD;int np=P.size();vector<int>prefidx(np*np*np,-1);
 auto flat=[&](array<int,3>p){return (p[0]*np+p[1])*np+p[2];};
 for(int a=0;a<np;a++)for(int b=a;b<np;b++)for(int c=b;c<np;c++){
  prefidx[flat({a,b,c})]=prefix.size();prefix.push_back({a,b,c});array<int,15>d;for(int h=0;h<e;h++){auto[x,y]=E[h];d[h]=(P[a][x]!=P[a][y])+(P[b][x]!=P[b][y])+(P[c][x]!=P[c][y]);}preD.push_back(d);
 }
 vector<int>ix(k);for(int i=0;i<k;i++)ix[i]=i;vector<vector<int>>pmaps,partperm;do{
  vector<int>g(64);for(int m=0;m<64;m++)for(int i=0;i<k;i++)if(m>>ix[i]&1)g[m]|=1<<i;pmaps.push_back(g);
  vector<int>p;for(auto &v:P){vector<int>q(k);for(int i=0;i<k;i++)q[i]=v[ix[i]];p.push_back(partid.at(eq(q)));}partperm.push_back(p);
 }while(next_permutation(ix.begin(),ix.end()));
 // Complete independent suffix BFS.
 set<Mask>seen;vector<Mask>reps;long long raw=0;
 for(int a=0;a<64;a++)for(int b=a;b<64;b++)for(int c=b;c<64;c++)for(int d=c;d<64;d++){
  raw++;Mask q={a,b,c,d};if(seen.count(q))continue;reps.push_back(q);vector<Mask>todo={q};seen.insert(q);
  while(!todo.empty()){auto x=todo.back();todo.pop_back();for(int i=0;i<5;i++){auto y=x;for(auto&m:y)if(((m>>i)^(m>>(i+1)))&1)m^=3<<i;sort(y.begin(),y.end());if(seen.insert(y).second)todo.push_back(y);}}
 }
 if(seen.size()!=raw)throw runtime_error("coverage");
 // Independent separator check: components formed using union-find, rather than flood-fill.
 auto glued=[&](int*sup,int edge){
  for(int m=0;m<64;m++){
   if(__builtin_popcount((unsigned)m)>4)continue;bool disj=true;int u=0;for(int i=0;i<6;i++)if(m>>i&1){if(u&sup[i]){disj=false;break;}u|=sup[i];}if(!disj)continue;
   int parent[6];for(int i=0;i<6;i++)parent[i]=i;
   auto root=[&](int i){while(i!=parent[i])i=parent[i];return i;};
   for(int h=0;h<e;h++)if(edge>>h&1){auto[a,b]=E[h];if(!(m>>a&1)&&!(m>>b&1))parent[root(a)]=root(b);}
   int n=0;for(int i=0;i<6;i++)if(!(m>>i&1)&&root(i)==i)n++;
   if(n>=2)return true;
  }return false;
 };
 // Literal column words give masks of differing signs on shared nonzero support.
 vector<vector<int>>bits(64);for(int m=0;m<64;m++){
  set<int>q;for(int v=0;v<64;v++){vector<int>w(6);for(int i=0;i<6;i++)if(m>>i&1)w[i]=1+(v>>i&1);int z=0;for(int h=0;h<e;h++){auto[a,b]=E[h];if(w[a]&&w[b]&&w[a]!=w[b])z|=1<<h;}q.insert(z);}bits[m]=vector<int>(q.begin(),q.end());
 }
 cout<<"independent 6-word suffix BFS "<<raw<<" -> "<<reps.size()<<", prefix "<<prefix.size()<<endl;
 int skip=0,done=0;long long mincount=0;set<Key>result;
 for(auto ss:reps){
  int sup[6]={};for(int i=0;i<4;i++)for(int j=0;j<6;j++)if(ss[i]>>j&1)sup[j]|=1<<i;
  int D[15],L[15],cap[15],rad[15],N=1,edge=0;
  for(int h=0;h<e;h++){auto[a,b]=E[h];D[h]=__builtin_popcount((unsigned)(sup[a]^sup[b]));L[h]=__builtin_popcount((unsigned)(sup[a]&sup[b]));cap[h]=min(max(0,3-D[h]),L[h]);rad[h]=N;N*=cap[h]+1;if(L[h]&&D[h]<3)edge|=1<<h;}
  if(glued(sup,edge)){skip++;continue;}done++;
  // Direct product of column possibilities, distinct from the first dense DP;
  // high states use unary bit vector dominance.
  bool dense=N<=1048576;vector<unsigned char>ok(dense?N:0);unordered_set<Z>states;
  int val[15]={};int prior[4]={};
  function<void(int)>prod=[&](int j){
   if(j==4){if(dense){int z=0;for(int i=0;i<e;i++)z+=min(val[i],cap[i])*rad[i];ok[z]=1;}else{Z z=0;for(int i=0;i<e;i++)z|=((Z(1)<<min(val[i],cap[i]))-1)<<(3*i);states.insert(z);}return;}
   int begin=j&&ss[j]==ss[j-1]?prior[j-1]:0;
   for(int t=begin;t<(int)bits[ss[j]].size();t++){prior[j]=t;int m=bits[ss[j]][t];for(int i=0;i<e;i++)val[i]+=m>>i&1;prod(j+1);for(int i=0;i<e;i++)val[i]-=m>>i&1;}
  };prod(0);
  if(dense)for(int h=0;h<e;h++)if(cap[h])for(int i=N-1;i>=0;i--)if(i/rad[h]%(cap[h]+1)<cap[h]&&ok[i+rad[h]])ok[i]=1;
  vector<Z>sv(states.begin(),states.end());vector<vector<int>>inv(45);
  if(!dense){sort(sv.begin(),sv.end(),[](Z a,Z b){return __builtin_popcountll(a)>__builtin_popcountll(b);});for(int i=0;i<(int)sv.size();i++){Z z=sv[i];while(z){Z b=z&-z;z^=b;inv[__builtin_ctzll(b)].push_back(i);}}}
  unordered_map<Z,bool>memo;
  auto sparse_ok=[&](Z d){if(!d)return true;auto it=memo.find(d);if(it!=memo.end())return it->second;int h=-1;for(Z q=d;q;q&=q-1){int b=__builtin_ctzll(q);if(h<0||inv[b].size()<inv[h].size())h=b;}bool yes=false;for(int i:inv[h])if((sv[i]&d)==d){yes=true;break;}memo[d]=yes;return yes;};
  vector<int>H;if(!dense)for(size_t h=0;h<pmaps.size();h++){auto &g=pmaps[h];Mask t={g[ss[0]],g[ss[1]],g[ss[2]],g[ss[3]]};sort(t.begin(),t.end());if(t==ss)H.push_back(h);}
  vector<unsigned char>covered(dense?0:prefix.size());
  for(size_t i=0;i<prefix.size();i++){
   if(!dense){if(covered[i])continue;auto p=prefix[i];for(int h:H){auto &pm=partperm[h];array<int,3>q={pm[p[0]],pm[p[1]],pm[p[2]]};sort(q.begin(),q.end());covered[prefidx[flat(q)]]=1;}}
   int d1=0,actual=0;Z d2=0;bool ok0=true;
   for(int h=0;h<e;h++){int need=max(0,3-D[h]-preD[i][h]);if(need>cap[h]){ok0=false;break;}if(need)actual|=1<<h;if(dense)d1+=need*rad[h];else d2|=((Z(1)<<need)-1)<<(3*h);}
   if(!ok0||(dense?bool(ok[d1]):sparse_ok(d2)))continue;
   if(glued(sup,actual))continue;
   auto p=prefix[i];vector<vector<int>>pc={P[p[0]],P[p[1]],P[p[2]]};vector<int>sm(ss.begin(),ss.end());if(!minimal(pc,sm))continue;mincount++;result.insert(*orbit(pc,sm).begin());
  }
  if(done%100==0)cout<<"verified suffix reps "<<done<<" types "<<result.size()<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<endl;
 }
 set<Key>claim;ifstream in("/tmp/a373-local-atlas-6-final.txt");Z z;while(in>>z){auto[p,s]=unpack(z,6);claim.insert(*orbit(p,s).begin());}
 if(result!=claim)throw runtime_error("complete atlas6 disagreement");
 cout<<"independent complete atlas6 processed "<<done<<" separator-skipped "<<skip<<" canonical "<<result.size()<<" exact agreement seconds "<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<endl;
}
