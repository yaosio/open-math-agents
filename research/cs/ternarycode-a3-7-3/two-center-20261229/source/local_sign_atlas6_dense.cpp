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
using namespace std;
using Key=uint64_t;
vector<pair<int,int>> pairs(int k){vector<pair<int,int>> q;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)q.push_back({i,j});return q;}
Key key(const vector<vector<int>>&pc,const vector<int>&sm){
 vector<int>a,b=sm;for(auto &p:pc){int m[3]={-1,-1,-1},z=0,next=0;for(int x:p){if(m[x]<0)m[x]=next++;z=z*3+m[x];}a.push_back(z);}
 sort(a.begin(),a.end());sort(b.begin(),b.end());Key z=0;for(auto x:a)z=(z<<10)|x;for(auto x:b)z=(z<<6)|x;return z;
}
pair<vector<vector<int>>,vector<int>> unpack(Key z,int k){
 vector<int>s(4);for(int i=3;i>=0;i--){s[i]=z&63;z>>=6;}vector<vector<int>>p(3,vector<int>(k));for(int i=2;i>=0;i--){int a=z&1023;z>>=10;for(int j=k-1;j>=0;j--){p[i][j]=a%3;a/=3;}}return {p,s};
}
int main(){
 // A separate full 3/4 enumeration already found complete minimal obstructions. Use those types as the necessary local filter.
 vector<Key> small[7];for(int kk=3;kk<=5;kk++){
  ifstream in("/tmp/a373-local-atlas-"+to_string(kk)+".txt");uint64_t z;
  while(in>>z){vector<int>s(4);int sw=kk==5?6:5,pw=kk==5?8:7;for(int i=3;i>=0;i--){s[i]=z&((1<<sw)-1);z>>=sw;}vector<vector<int>>p(3,vector<int>(kk));for(int i=2;i>=0;i--){int a=z&((1<<pw)-1);z>>=pw;for(int j=kk-1;j>=0;j--){p[i][j]=a%3;a/=3;}}small[kk].push_back(key(p,s));}
 }
 // Build raw bad3/4 sets by undoing row normalization of each minimal type.
 unordered_set<Key> mins[7];
 for(int kk=3;kk<=5;kk++)for(auto zz:small[kk]){
  auto [p,s]=unpack(zz,kk);vector<int>ix(kk);for(int i=0;i<kk;i++)ix[i]=i;
  do{vector<vector<int>>q(3,vector<int>(kk));vector<int>t(4);for(int i=0;i<3;i++)for(int j=0;j<kk;j++)q[i][j]=p[i][ix[j]];for(int i=0;i<4;i++)for(int j=0;j<kk;j++)if(s[i]>>ix[j]&1)t[i]|=1<<j;mins[kk].insert(key(q,t));}while(next_permutation(ix.begin(),ix.end()));
 }
 int k=6,e=k*(k-1)/2;auto E=pairs(k);auto tic=chrono::steady_clock::now();
 vector<int>ix(k);for(int i=0;i<k;i++)ix[i]=i;vector<vector<int>>perms,pmaps;
 do{perms.push_back(ix);vector<int>pm(1<<k);for(int m=0;m<(1<<k);m++)for(int i=0;i<k;i++)if(m>>ix[i]&1)pm[m]|=1<<i;pmaps.push_back(pm);}while(next_permutation(ix.begin(),ix.end()));
 auto canon=[&](const vector<vector<int>>&p,const vector<int>&s){
  Key best=~0ULL;for(size_t h=0;h<perms.size();h++){auto &ix=perms[h];vector<vector<int>>q(3,vector<int>(k));vector<int>t(4);for(int i=0;i<3;i++)for(int j=0;j<k;j++)q[i][j]=p[i][ix[j]];for(int i=0;i<4;i++)t[i]=pmaps[h][s[i]];best=min(best,key(q,t));}return best;
 };
 auto contains_bad_small=[&](const vector<vector<int>>&p,const vector<int>&s){
  // pair impossible irrespective of signs
  for(auto[a,b]:E){int d=0;for(auto &c:p)d+=c[a]!=c[b];for(int m:s)d+=((m>>a)&1)||((m>>b)&1);if(d<3)return true;}
  // all proper minimal obstructions of size3 and4
  for(int mask=1;mask<(1<<k);mask++){
   int kk=__builtin_popcount((unsigned)mask);if(kk<3||kk>5)continue;
   vector<vector<int>>q(3);vector<int>t(4);for(int c=0;c<3;c++)for(int i=0;i<k;i++)if(mask>>i&1)q[c].push_back(p[c][i]);for(int c=0;c<4;c++){int j=0;for(int i=0;i<k;i++)if(mask>>i&1){if(s[c]>>i&1)t[c]|=1<<j;j++;}}
   if(mins[kk].count(key(q,t)))return true;
  }return false;
 };
 vector<vector<int>>parts;vector<int>v(k);function<void(int,int)> rec=[&](int i,int m){if(i==k){parts.push_back(v);return;}for(int a=0;a<min(3,m+1);a++){v[i]=a;rec(i+1,max(m,a+1));}};rec(0,0);
 vector<array<int,3>>prefix;vector<array<int,15>>distpre;
 for(int a=0;a<(int)parts.size();a++)for(int b=a;b<(int)parts.size();b++)for(int c=b;c<(int)parts.size();c++){
  prefix.push_back({a,b,c});array<int,15>d;for(int h=0;h<e;h++){auto[i,j]=E[h];d[h]=(parts[a][i]!=parts[a][j])+(parts[b][i]!=parts[b][j])+(parts[c][i]!=parts[c][j]);}distpre.push_back(d);
 }
 vector<array<int,4>>suffix;long long raw=0;set<array<int,4>>seen;
 for(int a=0;a<(1<<k);a++)for(int b=a;b<(1<<k);b++)for(int c=b;c<(1<<k);c++)for(int d=c;d<(1<<k);d++){
  raw++;array<int,4>q={a,b,c,d};if(seen.count(q))continue;suffix.push_back(q);vector<array<int,4>>todo={q};seen.insert(q);
  while(!todo.empty()){auto x=todo.back();todo.pop_back();for(int i=0;i<k-1;i++){auto y=x;for(auto &m:y)if(((m>>i)^(m>>(i+1)))&1)m^=3<<i;sort(y.begin(),y.end());if(seen.insert(y).second)todo.push_back(y);}}
 }
 cout<<"prefix patterns "<<prefix.size()<<" suffix raw "<<raw<<" -> "<<suffix.size()<<" row-isometry reps, joint screen "<<prefix.size()*suffix.size()<<endl;
 vector<vector<int>>opts(1<<k);
 for(int m=0;m<(1<<k);m++){
  set<int>q;for(int s=m;;s=(s-1)&m){int bits=0;for(int h=0;h<e;h++){auto[a,b]=E[h];if((m>>a&1)&&(m>>b&1)&&(((s>>a)^(s>>b))&1))bits|=1<<h;}q.insert(bits);if(s==0)break;}opts[m]=vector<int>(q.begin(),q.end());
 }
 long long bad=0,minbad=0,statecount=0;unordered_set<Key>result;int skipsep=0,skiphigh=0,done=0;
 auto save=[&](){ofstream out("/tmp/a373-local-atlas-6-dense.txt");for(auto x:result)out<<x<<"\n";};
 auto separated=[&](int *sup,int *g){
  for(int rem=0;rem<64;rem++){int V=63^rem;if(__builtin_popcount((unsigned)V)<2)continue;
   bool disj=true;for(auto[a,b]:E)if((rem>>a&1)&&(rem>>b&1)&&(sup[a]&sup[b])){disj=false;break;}if(!disj)continue;
   int reach=V&-V,front=reach;while(front){int i=__builtin_ctz((unsigned)front);front^=1<<i;int u=g[i]&V&~reach;reach|=u;front|=u;}
   if(reach!=V)return true;
  }return false;
 };
 for(auto ss:suffix){
  int sup[6]={};for(int j=0;j<4;j++)for(int i=0;i<k;i++)if(ss[j]>>i&1)sup[i]|=1<<j;
  int dis[15],L[15],cap[15],rad[15];long long ns=1;int g[6]={};
  for(int h=0;h<e;h++){auto[a,b]=E[h];dis[h]=__builtin_popcount((unsigned)(sup[a]^sup[b]));L[h]=__builtin_popcount((unsigned)(sup[a]&sup[b]));cap[h]=min(max(0,3-dis[h]),L[h]);rad[h]=ns;ns*=cap[h]+1;if(dis[h]<3&&L[h]){g[a]|=1<<b;g[b]|=1<<a;}}if(separated(sup,g)){skipsep++;continue;}if(ns>1048576){skiphigh++;continue;}int nstate=int(ns);statecount+=nstate;done++;
  vector<unsigned char>A(nstate),B(nstate);vector<int>as={0},bs;A[0]=1;
  for(int m:ss){
   fill(B.begin(),B.end(),0);bs.clear();
   for(int d:as)for(int diff:opts[m]){int q=d;for(int h=0;h<e;h++)if((diff>>h&1)&&cap[h]&&d/rad[h]%(cap[h]+1)<cap[h])q+=rad[h];
    if(!B[q]){B[q]=1;bs.push_back(q);}}
   swap(A,B);swap(as,bs);
  }
  for(int d=nstate-1;d>=0;d--)if(A[d])for(int h=0;h<e;h++)if(cap[h]&&d/rad[h]%(cap[h]+1)>0)A[d-rad[h]]=1;
  for(size_t i=0;i<prefix.size();i++){
   int demand=0;bool ok=true;for(int h=0;h<e;h++){int need=max(0,3-dis[h]-distpre[i][h]);if(need>cap[h]){ok=false;break;}demand+=need*rad[h];}
   if(ok&&A[demand])continue;
   if(!ok)continue; // impossible pair means nonminimal.
   bad++;int actual[6]={};for(int h=0;h<e;h++)if(dis[h]+distpre[i][h]<3&&L[h]){auto[a,b]=E[h];actual[a]|=1<<b;actual[b]|=1<<a;}
   if(separated(sup,actual))continue;
   auto q=prefix[i];vector<vector<int>>p={parts[q[0]],parts[q[1]],parts[q[2]]};vector<int>s(ss.begin(),ss.end());
   if(contains_bad_small(p,s))continue;
   minbad++;result.insert(canon(p,s));
  }
  if(done%25==0){cout<<"completed "<<done<<" skipped disconnected "<<skipsep<<" high "<<skiphigh<<" types "<<result.size()<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<endl;save();}
 }
 cout<<"total mixed DP states "<<statecount<<" infeasible reps "<<bad<<" minimal reps "<<minbad<<" canonical6 "<<result.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<endl;
 save();cout<<"completed "<<done<<" skipped disconnected "<<skipsep<<" high "<<skiphigh<<endl;
}
