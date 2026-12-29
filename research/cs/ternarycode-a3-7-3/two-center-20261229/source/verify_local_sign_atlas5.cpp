#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;using Key=array<int,7>;using Mask=array<int,4>;
vector<pair<int,int>>pairs(int k){vector<pair<int,int>>z;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)z.push_back({i,j});return z;}
int eq(const vector<int>&p){int m=0,i=0;for(auto[a,b]:pairs(p.size())){if(p[a]==p[b])m|=1<<i;i++;}return m;}
Key key(const vector<vector<int>>&p,const vector<int>&s){Key q;for(int i=0;i<3;i++)q[i]=eq(p[i]);for(int i=0;i<4;i++)q[i+3]=s[i];sort(q.begin(),q.begin()+3);sort(q.begin()+3,q.end());return q;}
pair<vector<vector<int>>,vector<int>>unpack(uint64_t z,int k,bool newer){vector<int>s(4);for(int i=3;i>=0;i--){s[i]=z&(newer?63:31);z>>=newer?6:5;}vector<vector<int>>p(3,vector<int>(k));for(int i=2;i>=0;i--){int a=z&(newer?255:127);z>>=newer?8:7;for(int j=k-1;j>=0;j--){p[i][j]=a%3;a/=3;}}return {p,s};}
set<Key> orbit(const vector<vector<int>>&p,const vector<int>&s){int k=p[0].size();vector<int>ix(k);for(int i=0;i<k;i++)ix[i]=i;set<Key>out;do{
 vector<vector<int>>q(3,vector<int>(k));vector<int>t(4);for(int i=0;i<3;i++)for(int j=0;j<k;j++)q[i][j]=p[i][ix[j]];for(int i=0;i<4;i++)for(int j=0;j<k;j++)if(s[i]>>ix[j]&1)t[i]|=1<<j;out.insert(key(q,t));
}while(next_permutation(ix.begin(),ix.end()));return out;}
int main(){
 auto tic=chrono::steady_clock::now();set<Key>small[5];
 for(int k=3;k<=4;k++){ifstream in("/tmp/a373-local-atlas-"+to_string(k)+".txt");uint64_t z;while(in>>z){auto[p,s]=unpack(z,k,false);auto o=orbit(p,s);small[k].insert(o.begin(),o.end());}}
 const int k=5,e=10;auto E=pairs(5);
 auto minimal=[&](const vector<vector<int>>&p,const vector<int>&s){
  for(auto[a,b]:E){int d=0;for(auto &v:p)d+=v[a]!=v[b];for(int m:s)d+=((m>>a)&1)||((m>>b)&1);if(d<3)return false;}
  for(int mask=1;mask<31;mask++){int kk=__builtin_popcount((unsigned)mask);if(kk!=3&&kk!=4)continue;vector<vector<int>>q(3);vector<int>t(4);
   for(int i=0;i<3;i++)for(int j=0;j<k;j++)if(mask>>j&1)q[i].push_back(p[i][j]);
   for(int i=0;i<4;i++){int x=0;for(int j=0;j<k;j++)if(mask>>j&1){if(s[i]>>j&1)t[i]|=1<<x;x++;}}
   if(small[kk].count(key(q,t)))return false;
  }return true;
 };
 // Independently enumerate ternary column patterns directly, grouping by equality masks.
 map<int,vector<int>>rep;for(int x=0;x<243;x++){int y=x;vector<int>p(k);for(auto&a:p){a=y%3;y/=3;}rep.emplace(eq(p),p);}
 vector<vector<int>>P;for(auto &[m,p]:rep)P.push_back(p);vector<array<int,3>>prefix;vector<array<int,10>>preD;
 for(size_t a=0;a<P.size();a++)for(size_t b=a;b<P.size();b++)for(size_t c=b;c<P.size();c++){
  prefix.push_back({int(a),int(b),int(c)});array<int,10>d;for(int i=0;i<e;i++){auto[x,y]=E[i];d[i]=(P[a][x]!=P[a][y])+(P[b][x]!=P[b][y])+(P[c][x]!=P[c][y]);}preD.push_back(d);
 }
 // Independent suffix row symmetry BFS by adjacent transposition generators.
 set<Mask>seen;vector<Mask>reps;long long raw=0;
 for(int a=0;a<32;a++)for(int b=a;b<32;b++)for(int c=b;c<32;c++)for(int d=c;d<32;d++){
  raw++;Mask q={a,b,c,d};if(seen.count(q))continue;reps.push_back(q);vector<Mask>todo={q};seen.insert(q);
  while(!todo.empty()){auto x=todo.back();todo.pop_back();for(int i=0;i<4;i++){auto y=x;for(auto &m:y)if(((m>>i)^(m>>(i+1)))&1)m^=3<<i;sort(y.begin(),y.end());if(seen.insert(y).second)todo.push_back(y);}}
 }
 if(seen.size()!=raw)throw runtime_error("suffix coverage failure");
 // Enumerate all literal signs for a column, retaining actual pair differences on shared nonzero positions.
 vector<vector<int>>bits(32);for(int m=0;m<32;m++){set<int>q;for(int v=0;v<32;v++){
  int z=0;for(int h=0;h<e;h++){auto[a,b]=E[h];int x=(m>>a&1)?1+(v>>a&1):0;int y=(m>>b&1)?1+(v>>b&1):0;if(x&&y&&x!=y)z|=1<<h;}q.insert(z);}bits[m]=vector<int>(q.begin(),q.end());}
 cout<<"independent suffix BFS "<<raw<<" -> "<<reps.size()<<" prefix "<<prefix.size()<<endl;
 long long bad=0,minbad=0;set<Key>canonical;
 for(auto ss:reps){
  int s[5]={};for(int j=0;j<4;j++)for(int i=0;i<k;i++)if(ss[j]>>i&1)s[i]|=1<<j;
  int fixed[10],cap[10],rad[10],N=1;
  for(int i=0;i<e;i++){auto[a,b]=E[i];fixed[i]=__builtin_popcount((unsigned)(s[a]^s[b]));cap[i]=min(__builtin_popcount((unsigned)(s[a]&s[b])),max(0,3-fixed[i]));rad[i]=N;N*=cap[i]+1;}
  vector<unsigned char>ok(N);
  // Independently enumerate literal column quadruples. Count differences bitwise,
  // not by the first program's truncated-distance transition recurrence.
  for(int a:bits[ss[0]])for(int b:bits[ss[1]])for(int c:bits[ss[2]])for(int d:bits[ss[3]]){
   int z=0;for(int i=0;i<e;i++){int h=((a>>i)&1)+((b>>i)&1)+((c>>i)&1)+((d>>i)&1);z+=min(h,cap[i])*rad[i];}ok[z]=1;
  }
  for(int h=0;h<e;h++)if(cap[h])for(int i=N-1;i>=0;i--)if(i/rad[h]%(cap[h]+1)<cap[h]&&ok[i+rad[h]])ok[i]=1;
  for(size_t i=0;i<prefix.size();i++){
   int z=0;bool possible=true;
   for(int h=0;h<e;h++){int v=max(0,3-fixed[h]-preD[i][h]);if(v>cap[h]){possible=false;break;}z+=v*rad[h];}
   if(possible&&ok[z])continue;
   bad++;auto p=prefix[i];vector<vector<int>>pc={P[p[0]],P[p[1]],P[p[2]]};vector<int>sm(ss.begin(),ss.end());
   if(!minimal(pc,sm))continue;
   minbad++;canonical.insert(*orbit(pc,sm).begin());
  }
 }
 set<Key>claimed;ifstream in("/tmp/a373-local-atlas-5.txt");uint64_t z;while(in>>z){auto[p,s]=unpack(z,5,true);claimed.insert(*orbit(p,s).begin());}
 if(canonical!=claimed)throw runtime_error("atlas5 discrepancy");
 cout<<"independent 5-word infeasible reps "<<bad<<" minimal reps "<<minbad<<" canonical "<<canonical.size()<<" exact list agreement seconds "<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<endl;
}
