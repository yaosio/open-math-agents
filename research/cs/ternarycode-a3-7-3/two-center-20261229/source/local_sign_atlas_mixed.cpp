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
 sort(a.begin(),a.end());sort(b.begin(),b.end());Key z=0;for(auto x:a)z=(z<<8)|x;for(auto x:b)z=(z<<6)|x;return z;
}
pair<vector<vector<int>>,vector<int>> unpack(Key z,int k){
 vector<int>s(4);for(int i=3;i>=0;i--){s[i]=z&63;z>>=6;}vector<vector<int>>p(3,vector<int>(k));for(int i=2;i>=0;i--){int a=z&255;z>>=8;for(int j=k-1;j>=0;j--){p[i][j]=a%3;a/=3;}}return {p,s};
}
int main(){
 // A separate full 3/4 enumeration already found complete minimal obstructions. Use those types as the necessary local filter.
 vector<Key> small[6];for(int kk=3;kk<=4;kk++){
  ifstream in("/tmp/a373-local-atlas-"+to_string(kk)+".txt");uint64_t z;
  while(in>>z){vector<int>s(4);for(int i=3;i>=0;i--){s[i]=z&31;z>>=5;}vector<vector<int>>p(3,vector<int>(kk));for(int i=2;i>=0;i--){int a=z&127;z>>=7;for(int j=kk-1;j>=0;j--){p[i][j]=a%3;a/=3;}}small[kk].push_back(key(p,s));}
 }
 // Build raw bad3/4 sets by undoing row normalization of each minimal type.
 unordered_set<Key> min4,min3;
 for(int kk=3;kk<=4;kk++)for(auto zz:small[kk]){
  auto [p,s]=unpack(zz,kk);vector<int>ix(kk);for(int i=0;i<kk;i++)ix[i]=i;
  do{vector<vector<int>>q(3,vector<int>(kk));vector<int>t(4);for(int i=0;i<3;i++)for(int j=0;j<kk;j++)q[i][j]=p[i][ix[j]];for(int i=0;i<4;i++)for(int j=0;j<kk;j++)if(s[i]>>ix[j]&1)t[i]|=1<<j;(kk==3?min3:min4).insert(key(q,t));}while(next_permutation(ix.begin(),ix.end()));
 }
 int k=5,e=k*(k-1)/2;auto E=pairs(k);auto tic=chrono::steady_clock::now();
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
   int kk=__builtin_popcount((unsigned)mask);if(kk!=3&&kk!=4)continue;
   vector<vector<int>>q(3);vector<int>t(4);for(int c=0;c<3;c++)for(int i=0;i<k;i++)if(mask>>i&1)q[c].push_back(p[c][i]);for(int c=0;c<4;c++){int j=0;for(int i=0;i<k;i++)if(mask>>i&1){if(s[c]>>i&1)t[c]|=1<<j;j++;}}
   if((kk==3?min3:min4).count(key(q,t)))return true;
  }return false;
 };
 vector<vector<int>>parts;vector<int>v(k);function<void(int,int)> rec=[&](int i,int m){if(i==k){parts.push_back(v);return;}for(int a=0;a<min(3,m+1);a++){v[i]=a;rec(i+1,max(m,a+1));}};rec(0,0);
 vector<array<int,3>>prefix;vector<array<int,10>>distpre;
 for(int a=0;a<(int)parts.size();a++)for(int b=a;b<(int)parts.size();b++)for(int c=b;c<(int)parts.size();c++){
  prefix.push_back({a,b,c});array<int,10>d;for(int h=0;h<e;h++){auto[i,j]=E[h];d[h]=(parts[a][i]!=parts[a][j])+(parts[b][i]!=parts[b][j])+(parts[c][i]!=parts[c][j]);}distpre.push_back(d);
 }
 vector<array<int,4>>suffix;long long raw=0;
 for(int a=0;a<(1<<k);a++)for(int b=a;b<(1<<k);b++)for(int c=b;c<(1<<k);c++)for(int d=c;d<(1<<k);d++){
  raw++;array<int,4>q={a,b,c,d};bool best=true;for(auto &pm:pmaps){array<int,4>t={pm[a],pm[b],pm[c],pm[d]};sort(t.begin(),t.end());if(t<q){best=false;break;}}if(best)suffix.push_back(q);
 }
 cout<<"prefix patterns "<<prefix.size()<<" suffix raw "<<raw<<" -> "<<suffix.size()<<" row-isometry reps, joint screen "<<prefix.size()*suffix.size()<<endl;
 vector<vector<int>>opts(1<<k);
 for(int m=0;m<(1<<k);m++){
  set<int>q;for(int s=m;;s=(s-1)&m){int bits=0;for(int h=0;h<e;h++){auto[a,b]=E[h];if((m>>a&1)&&(m>>b&1)&&(((s>>a)^(s>>b))&1))bits|=1<<h;}q.insert(bits);if(s==0)break;}opts[m]=vector<int>(q.begin(),q.end());
 }
 long long bad=0,minbad=0,statecount=0;unordered_set<Key>result;
 for(auto ss:suffix){
  int sup[5]={};for(int j=0;j<4;j++)for(int i=0;i<k;i++)if(ss[j]>>i&1)sup[i]|=1<<j;
  int dis[10],L[10],cap[10],rad[10],nstate=1;
  for(int h=0;h<e;h++){auto[a,b]=E[h];dis[h]=__builtin_popcount((unsigned)(sup[a]^sup[b]));L[h]=__builtin_popcount((unsigned)(sup[a]&sup[b]));cap[h]=min(max(0,3-dis[h]),L[h]);rad[h]=nstate;nstate*=cap[h]+1;}statecount+=nstate;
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
   bad++;auto q=prefix[i];vector<vector<int>>p={parts[q[0]],parts[q[1]],parts[q[2]]};vector<int>s(ss.begin(),ss.end());
   if(contains_bad_small(p,s))continue;
   minbad++;result.insert(canon(p,s));
  }
 }
 cout<<"total mixed DP states "<<statecount<<" infeasible reps "<<bad<<" minimal reps "<<minbad<<" canonical5 "<<result.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<endl;
 ofstream out("/tmp/a373-local-atlas-5.txt");for(auto x:result)out<<x<<"\n";
}
