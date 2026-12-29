#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Key=array<int,7>; // prefix equality masks and suffix membership masks
vector<pair<int,int>> pairs(int k){vector<pair<int,int>>z;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)z.push_back({i,j});return z;}
int equalmask(const vector<int>&v){int x=0,j=0;for(auto [a,b]:pairs(v.size())){if(v[a]==v[b])x|=1<<j;j++;}return x;}
Key key(const vector<vector<int>>&p,const vector<int>&s){Key a;for(int i=0;i<3;i++)a[i]=equalmask(p[i]);for(int i=0;i<4;i++)a[3+i]=s[i];sort(a.begin(),a.begin()+3);sort(a.begin()+3,a.end());return a;}
Key canon(const vector<vector<int>>&p,const vector<int>&s){int k=p[0].size();vector<int>ix(k);for(int i=0;i<k;i++)ix[i]=i;Key best;best.fill(1000);do{
 vector<vector<int>>q(3,vector<int>(k));vector<int>r(4);for(int i=0;i<3;i++)for(int j=0;j<k;j++)q[i][j]=p[i][ix[j]];
 for(int i=0;i<4;i++)for(int j=0;j<k;j++)if(s[i]>>ix[j]&1)r[i]|=1<<j;best=min(best,key(q,r));
}while(next_permutation(ix.begin(),ix.end()));return best;}
pair<vector<vector<int>>,vector<int>> unpack(uint64_t u,int k){
 vector<int>s(4);for(int i=3;i>=0;i--){s[i]=u&31;u>>=5;}vector<vector<int>>p(3,vector<int>(k));for(int i=2;i>=0;i--){int z=u&127;u>>=7;for(int j=k-1;j>=0;j--){p[i][j]=z%3;z/=3;}}return {p,s};
}
set<Key> bad3;
void verify(int k){
 auto E=pairs(k);int e=E.size(),nstate=1<<(2*e);vector<int>p5(e,1),p4(e,1);for(int i=1;i<e;i++){p5[i]=p5[i-1]*5;p4[i]=p4[i-1]*4;}
 // Generate all ternary columns directly; quotient by their equality masks.
 map<int,vector<int>>rep;int n=1;for(int i=0;i<k;i++)n*=3;
 for(int x=0;x<n;x++){vector<int>v(k);int y=x;for(auto &a:v){a=y%3;y/=3;}rep.emplace(equalmask(v),v);}
 vector<vector<int>>P;for(auto &[m,p]:rep)P.push_back(p);vector<array<int,3>>pre;vector<int>demand;
 for(int a=0;a<(int)P.size();a++)for(int b=a;b<(int)P.size();b++)for(int c=b;c<(int)P.size();c++){
  pre.push_back({a,b,c});int z=0;for(int i=0;i<e;i++){auto[x,y]=E[i];z+=p4[i]*(3-(P[a][x]!=P[a][y])-(P[b][x]!=P[b][y])-(P[c][x]!=P[c][y]));}demand.push_back(z);
 }
 vector<vector<int>>col(1<<k);
 for(int m=0;m<(1<<k);m++){
  set<int>opts;
  for(int s=0;s<(1<<k);s++){
   vector<int>w(k);for(int i=0;i<k;i++)if(m>>i&1)w[i]=1+(s>>i&1);
   int z=0;for(int i=0;i<e;i++){auto[a,b]=E[i];z+=(w[a]!=w[b])*p5[i];}opts.insert(z);
  }
  col[m]=vector<int>(opts.begin(),opts.end());
 }
 auto t=chrono::steady_clock::now();long long count=0,mincount=0;set<Key> result;vector<int> ds5(p5.back()*5);for(int i=0;i<(int)ds5.size();i++){int y=i,z=0;for(int j=0;j<e;j++){z+=min(y%5,3)*p4[j];y/=5;}ds5[i]=z;}
 for(int a=0;a<(1<<k);a++)for(int b=a;b<(1<<k);b++)for(int c=b;c<(1<<k);c++)for(int d=c;d<(1<<k);d++){
  vector<unsigned char>ok(nstate);
  // Literal enumeration of four independent columns, base5 distance vector (no capped transitions).
  for(int x:col[a])for(int y:col[b])for(int z:col[c])for(int w:col[d])ok[ds5[x+y+z+w]]=1;
  // Independent axiswise downward maximum scan.
  for(int r=0;r<e;r++)for(int i=nstate-1;i>=0;i--)if(((i>>(2*r))&3)<3&&ok[i+p4[r]])ok[i]=1;
  for(int i=0;i<(int)pre.size();i++)if(!ok[demand[i]]){
   count++;auto q=pre[i];vector<vector<int>>pc={P[q[0]],P[q[1]],P[q[2]]};vector<int>sm={a,b,c,d};
   bool nonmin=false;
   if(k==3){bad3.insert(key(pc,sm));for(auto [r,s]:E){int v=0;for(auto &col:pc)v+=col[r]!=col[s];for(int m:sm)v+=((m>>r)&1)||((m>>s)&1);if(v<3)nonmin=true;}}
   else for(int om=0;om<4;om++){
    vector<vector<int>>q3(3);vector<int>s3(4);for(int g=0;g<3;g++)for(int l=0;l<4;l++)if(l!=om)q3[g].push_back(pc[g][l]);
    for(int g=0;g<4;g++){int j=0;for(int l=0;l<4;l++)if(l!=om){if(sm[g]>>l&1)s3[g]|=1<<j;j++;}}
    if(bad3.count(key(q3,s3)))nonmin=true;
   }
   if(nonmin)continue;mincount++;result.insert(canon(pc,sm));
  }
 }
 set<Key>claimed;ifstream in("/tmp/a373-local-atlas-"+to_string(k)+".txt");uint64_t x;while(in>>x){auto [pc,sm]=unpack(x,k);claimed.insert(canon(pc,sm));}
 if(result!=claimed)throw runtime_error("atlas disagreement");
 cout<<"independent k="<<k<<" infeasible "<<count<<" minimal raw "<<mincount<<" canonical "<<result.size()<<" exact list agreement, seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
int main(){verify(3);verify(4);}
