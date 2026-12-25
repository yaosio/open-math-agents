#include <bits/stdc++.h>
using namespace std;using U=uint64_t;
struct W{int p,g,c,a,l;vector<pair<int,int>>eq;vector<pair<int,int>>con;};
int B,L,K,N,P,M;vector<W>wit;vector<vector<int>>by_pair;vector<vector<pair<int,int>>>checks;vector<vector<pair<int,int>>>constants;vector<int>live_count;vector<char>alive;vector<int>word;long long nodes=0,branches=0,leaves=0,pruned=0;int best=100000;
int oldpos(int x,int gap){return x<gap?x:x>gap?x-1:-1;}
void build(){P=4*(B+1);N=B+2*L-1;by_pair.resize(P);checks.resize(N);constants.resize(N);
for(int g=0;g<=B;g++)for(int c=0;c<4;c++)for(int l=1;l<=L;l++)for(int a=max(0,g-2*l+1);a<=g;a++){
 W z;z.p=g*4+c;z.g=g;z.c=c;z.a=a;z.l=l;int id=wit.size();
 for(int j=0;j<l;j++){int x=oldpos(a+j,g),y=oldpos(a+j+l,g);
 if(x<0||y<0){int pos=max(x,y);z.con.emplace_back(pos,c);constants[pos].emplace_back(id,c);}
 else{z.eq.emplace_back(x,y);checks[y].emplace_back(id,x);}
 }wit.push_back(move(z));by_pair[g*4+c].push_back(id);}
 M=wit.size();alive.assign(M,1);live_count.resize(P);for(int p=0;p<P;p++)live_count[p]=by_pair[p].size();}
bool sf_append(){int n=word.size();for(int l=1;2*l<=n;l++){bool same=true;for(int i=n-2*l;i<n-l;i++)if(word[i]!=word[i+l]){same=false;break;}if(same)return false;}return true;}
bool dfs(int k,int safe){nodes++;int n=word.size();if(safe>=K){pruned++;return true;}if(n==N){leaves++;cout<<"COUNTEREXAMPLE "<<safe<<" ";for(int c:word)cout<<c;cout<<endl;return false;}
 for(int c=0;c<min(4,k+1);c++){word.push_back(c);if(!sf_append()){word.pop_back();continue;}branches++;vector<int>undo;int ss=safe;
  auto drop=[&](int id){if(alive[id]){alive[id]=0;undo.push_back(id);if(--live_count[wit[id].p]==0)ss++;}};
  for(auto[id,x]:checks[n])if(word[x]!=c)drop(id);
  for(auto[id,x]:constants[n])if(x!=c)drop(id);
  if(!dfs(max(k,c+1),ss))return false;
  for(int id:undo){alive[id]=1;live_count[wit[id].p]++;}word.pop_back();
 }return true;}
int main(int argc,char**argv){B=atoi(argv[1]);L=atoi(argv[2]);K=atoi(argv[3]);auto t=chrono::steady_clock::now();build();bool z=dfs(0,0);cout<<"B "<<B<<" L "<<L<<" K "<<K<<" result "<<z<<" witnesses "<<M<<" nodes "<<nodes<<" pruned "<<pruned<<" leaves "<<leaves<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return !z;}
