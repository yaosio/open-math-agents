#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;using Key=uint64_t;
int P=2,S=5;
vector<pair<int,int>>pairs(int k){vector<pair<int,int>>z;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)z.push_back({i,j});return z;}
Key key(const vector<vector<int>>&p,const vector<int>&s){
 vector<int>a,b=s;for(auto &v:p){int m[3]={-1,-1,-1},z=0,next=0;for(int x:v){if(m[x]<0)m[x]=next++;z=z*3+m[x];}a.push_back(z);}sort(a.begin(),a.end());sort(b.begin(),b.end());
 Key z=0;for(auto x:a)z=(z<<8)|x;for(auto x:b)z=(z<<6)|x;return z;
}
pair<vector<vector<int>>,vector<int>>unpack(Key z,int k){vector<int>s(S);for(int i=S-1;i>=0;i--){s[i]=z&63;z>>=6;}vector<vector<int>>p(P,vector<int>(k));for(int i=P-1;i>=0;i--){int a=z&255;z>>=8;for(int j=k-1;j>=0;j--){p[i][j]=a%3;a/=3;}}return {p,s};}
unordered_set<Key>small[6];
void run(int k){
 auto tic=chrono::steady_clock::now();auto E=pairs(k);int e=E.size();
 vector<int>ix(k);for(int i=0;i<k;i++)ix[i]=i;vector<vector<int>>perms,pmaps;
 do{perms.push_back(ix);vector<int>pm(1<<k);for(int m=0;m<(1<<k);m++)for(int i=0;i<k;i++)if(m>>ix[i]&1)pm[m]|=1<<i;pmaps.push_back(pm);}while(next_permutation(ix.begin(),ix.end()));
 auto canonical=[&](const vector<vector<int>>&p,const vector<int>&s){
  Key best=~Key(0);for(size_t h=0;h<perms.size();h++){auto &ix=perms[h];vector<vector<int>>q(P,vector<int>(k));vector<int>t(S);for(int i=0;i<P;i++)for(int j=0;j<k;j++)q[i][j]=p[i][ix[j]];for(int i=0;i<S;i++)t[i]=pmaps[h][s[i]];best=min(best,key(q,t));}return best;};
 auto minimal=[&](const vector<vector<int>>&p,const vector<int>&s){
  for(auto[a,b]:E){int d=0;for(auto&v:p)d+=v[a]!=v[b];for(int m:s)d+=((m>>a)&1)||((m>>b)&1);if(d<3)return false;}
  for(int m=1;m<(1<<k)-1;m++){int r=__builtin_popcount((unsigned)m);if(r<3)continue;vector<vector<int>>q(P);vector<int>t(S);
   for(int i=0;i<P;i++)for(int j=0;j<k;j++)if(m>>j&1)q[i].push_back(p[i][j]);for(int i=0;i<S;i++){int a=0;for(int j=0;j<k;j++)if(m>>j&1){if(s[i]>>j&1)t[i]|=1<<a;a++;}}
   if(small[r].count(key(q,t)))return false;
  }return true;};
 vector<vector<int>>parts;vector<int>z(k);function<void(int,int)>partrec=[&](int i,int m){if(i==k){parts.push_back(z);return;}for(int a=0;a<min(3,m+1);a++){z[i]=a;partrec(i+1,max(m,a+1));}};partrec(0,0);
 vector<vector<int>>pre;vector<vector<int>>pd;vector<int>pp;
 function<void(int,int)>pre_rec=[&](int j,int start){if(j==P){pre.push_back(pp);vector<int>d(e);for(int h=0;h<e;h++){auto[a,b]=E[h];for(int i:pp)d[h]+=parts[i][a]!=parts[i][b];}pd.push_back(d);return;}for(int i=start;i<(int)parts.size();i++){pp.push_back(i);pre_rec(j+1,i);pp.pop_back();}};pre_rec(0,0);
 vector<vector<int>>suf;set<vector<int>>seen;vector<int>ss;long long raw=0;
 function<void(int,int)>sufrec=[&](int j,int begin){if(j==S){raw++;if(seen.count(ss))return;suf.push_back(ss);vector<vector<int>>todo={ss};seen.insert(ss);while(!todo.empty()){auto x=todo.back();todo.pop_back();for(int i=0;i<k-1;i++){auto y=x;for(auto &m:y)if(((m>>i)^(m>>(i+1)))&1)m^=3<<i;sort(y.begin(),y.end());if(seen.insert(y).second)todo.push_back(y);}}return;}for(int a=begin;a<(1<<k);a++){ss.push_back(a);sufrec(j+1,a);ss.pop_back();}};sufrec(0,0);
 cout<<"split "<<P<<"/"<<S<<" k "<<k<<" prefix "<<pre.size()<<" suffix raw "<<raw<<" -> "<<suf.size()<<endl;
 vector<vector<int>>opts(1<<k);for(int m=0;m<(1<<k);m++){set<int>q;for(int s=m;;s=(s-1)&m){int b=0;for(int h=0;h<e;h++){auto[a,c]=E[h];if((m>>a&1)&&(m>>c&1)&&(((s>>a)^(s>>c))&1))b|=1<<h;}q.insert(b);if(s==0)break;}opts[m]=vector<int>(q.begin(),q.end());}
 auto separated=[&](vector<int>&sup,vector<int>&g){for(int r=0;r<(1<<k);r++){int V=((1<<k)-1)^r;if(__builtin_popcount((unsigned)V)<2)continue;int mask=0;bool disj=true;for(int i=0;i<k;i++)if(r>>i&1){if(mask&sup[i]){disj=false;break;}mask|=sup[i];}if(!disj)continue;int reach=V&-V,front=reach;while(front){int i=__builtin_ctz((unsigned)front);front^=1<<i;int nxt=g[i]&V&~reach;reach|=nxt;front|=nxt;}if(reach!=V)return true;}return false;};
 long long bad=0,mb=0,total=0;int skip=0;unordered_set<Key>result;
 for(auto &sm:suf){
  vector<int>sup(k),g(k);for(int j=0;j<S;j++)for(int i=0;i<k;i++)if(sm[j]>>i&1)sup[i]|=1<<j;
  vector<int>dis(e),L(e),cap(e),rad(e);int N=1;
  for(int i=0;i<e;i++){auto[a,b]=E[i];dis[i]=__builtin_popcount((unsigned)(sup[a]^sup[b]));L[i]=__builtin_popcount((unsigned)(sup[a]&sup[b]));cap[i]=min(max(0,3-dis[i]),L[i]);rad[i]=N;N*=cap[i]+1;if(dis[i]<3&&L[i]){g[a]|=1<<b;g[b]|=1<<a;}}
  if(separated(sup,g)){skip++;continue;}total+=N;
  vector<unsigned char>A(N),B(N);A[0]=1;vector<int>as={0},bs;
  for(int m:sm){fill(B.begin(),B.end(),0);bs.clear();for(int d:as)for(int diff:opts[m]){int q=d;for(int h=0;h<e;h++)if((diff>>h&1)&&cap[h]&&d/rad[h]%(cap[h]+1)<cap[h])q+=rad[h];if(!B[q]){B[q]=1;bs.push_back(q);}}swap(A,B);swap(as,bs);}
  for(int d=N-1;d>=0;d--)if(A[d])for(int h=0;h<e;h++)if(cap[h]&&d/rad[h]%(cap[h]+1)>0)A[d-rad[h]]=1;
  for(size_t i=0;i<pre.size();i++){
   int demand=0;bool ok=true;for(int h=0;h<e;h++){int need=max(0,3-dis[h]-pd[i][h]);if(need>cap[h]){ok=false;break;}demand+=need*rad[h];}
   if(!ok||A[demand])continue;bad++;
   vector<vector<int>>p;for(int h:pre[i])p.push_back(parts[h]);if(!minimal(p,sm))continue;mb++;result.insert(canonical(p,sm));
  }
 }
 cout<<"split "<<P<<"/"<<S<<" k "<<k<<" states "<<total<<" separator-skipped "<<skip<<" infeasible screened "<<bad<<" minimal reps "<<mb<<" types "<<result.size()<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-tic).count()<<endl;
 ofstream out("/tmp/a373-prefix"+to_string(P)+"-atlas-"+to_string(k)+".txt");for(auto v:result){
  out<<v<<"\n";auto[p,s]=unpack(v,k);
  for(auto &ix:perms){vector<vector<int>>q(P,vector<int>(k));vector<int>t(S);for(int i=0;i<P;i++)for(int h=0;h<k;h++)q[i][h]=p[i][ix[h]];for(int i=0;i<S;i++)for(int h=0;h<k;h++)if(s[i]>>ix[h]&1)t[i]|=1<<h;small[k].insert(key(q,t));}
 }
}
int main(){for(int k=3;k<=5;k++)run(k);}
