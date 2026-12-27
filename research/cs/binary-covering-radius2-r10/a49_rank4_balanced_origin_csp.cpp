#include<bits/stdc++.h>
using namespace std;using U=uint32_t;using B=bitset<256>;
int q(int u){return bool((u&1)&&(u&2))^bool((u&4)&&(u&8))^bool(u&16);}
int ch(int u,int x){return 1-2*(__builtin_parity(u&x));}
struct C{array<int,8> var; B allowed;array<B,8>one;};
vector<C> cs;vector<pair<int,int>>inc[32];long long nodes=0,sol=0,cap=5000000;bool stop=false;array<long long,11>counts{};
void dfs(U ones,U zeros,vector<B> dom){
 if(++nodes>cap){stop=true;return;}
 bool change=true;while(change){
  change=false;if(__builtin_popcount(ones)>10)return;
  if(__builtin_popcount(ones)==10){U x=~ones&~zeros;if(x){zeros|=x;change=true;}}
  for(int i=0;i<(int)cs.size();i++){
   auto &c=cs[i];auto k=dom[i];
   for(int j=0;j<8;j++){U m=1u<<c.var[j];if(ones&m)k&=c.one[j];if(zeros&m)k&=~c.one[j];}
   if(k.none())return;dom[i]=k;
   for(int j=0;j<8;j++){
    U m=1u<<c.var[j];if((ones|zeros)&m)continue;
    if((k&c.one[j]).none()){zeros|=m;change=true;}
    else if((k&~c.one[j]).none()){ones|=m;change=true;}
   }
  }
  if(ones&zeros)return;
 }
 if((ones|zeros)==~0u){
  int k=__builtin_popcount(ones);if(k>10)return;
  int D=0;for(int h=1;h<32;h++)D+=max(1,__builtin_popcount(ones&[&](){U x=0;for(int j=0;j<32;j++)if(ones>>j&1)x|=1u<<(j^h);return x;}())/2);
  if(D>42+k)return;
  sol++;counts[k]++;if(sol<=5)cout<<"origin mask "<<ones<<" k "<<k<<"\n";return;
 }
 int j=-1,best=-1;
 for(int x=0;x<32;x++)if(!((ones|zeros)>>x&1)){
  int c=0;for(auto [i,p]:inc[x]){B a=dom[i]&cs[i].one[p],b=dom[i]&~cs[i].one[p];c+=256-min(a.count(),b.count());}
  if(c>best)best=c,j=x;
 }
 dfs(ones,zeros|(1u<<j),dom);if(stop)return;dfs(ones|(1u<<j),zeros,dom);
}
int main(){
 B allowed;int m;long long count;while(cin>>m>>count)if(count)allowed.set(m);
 set<U>planes;
 for(int a=1;a<32;a++)if(!q(a))for(int b=a+1;b<32;b++)if(!q(b)&&!q(a^b))planes.insert(1u|(1u<<a)|(1u<<b)|(1u<<(a^b)));
 assert(planes.size()==15);
 for(U s:planes){
  vector<int>J;for(int x=0;x<32;x++){bool ok=true;for(int u=0;u<32;u++)if((s>>u&1)&&ch(u,x)<0)ok=false;if(ok)J.push_back(x);}assert(J.size()==8);
  vector<int>L;int z=-1;for(int x:J)if(x<16&&x)L.push_back(x);else if(x>=16&&z<0)z=x;assert(L.size()==3&&z>=0);
  C c;c.allowed=allowed;
  for(int i=0;i<8;i++)c.var[i]=((i&1)?L[0]:0)^((i&2)?L[1]:0)^((i&4)?z:0);
  int idx=cs.size();for(int j=0;j<8;j++){for(int v=0;v<256;v++)if(v>>j&1)c.one[j].set(v);inc[c.var[j]].push_back({idx,j});}
  cs.push_back(c);
 }
 vector<B>D(cs.size(),allowed);auto start=chrono::steady_clock::now();dfs(0,0,D);
 cout<<"nodes "<<nodes<<" origin patterns "<<sol<<" capped "<<stop<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" counts ";for(int k=0;k<=10;k++)cout<<k<<":"<<counts[k]<<" ";cout<<"\n";
}
