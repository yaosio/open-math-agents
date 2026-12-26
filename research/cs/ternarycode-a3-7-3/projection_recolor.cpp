// Exact one-projection extension of an incumbent, allowing arbitrary recoloring.
// A punctured code with d>=2 can be lifted to distance >=3 iff its distance-two
// graph is properly 3-colored; a candidate is impossible once three forced colors
// occur among its neighbors. Prune entire coloring subtrees, not just individual
// complete colorings. Scope: keep all 99 projected words in one coordinate.
#include<bits/stdc++.h>
using namespace std;using W=array<int,7>;
int hd(W a,W b,int skip=-1){int d=0;for(int i=0;i<7;i++)if(i!=skip)d+=a[i]!=b[i];return d;}
int main(int ac,char**av){long long total=0,prune=0,roots=0,checks=0,leaves=0,unknown=0,potential=0;auto t=chrono::steady_clock::now();set<vector<W>> seen;
for(int arg=1;arg<ac;arg++){
 ifstream in(av[arg]);string x;vector<W>C;while(in>>x){W w;for(int i=0;i<7;i++)w[i]=x[i]-'0';C.push_back(w);}sort(C.begin(),C.end());if(!seen.insert(C).second)continue;assert(C.size()==99);for(int i=0;i<99;i++)for(int j=0;j<i;j++)assert(hd(C[i],C[j])>=3);
 for(int skip=0;skip<7;skip++){
  vector<int>adj[99];for(int i=0;i<99;i++)for(int j=0;j<i;j++)if(hd(C[i],C[j],skip)==2){adj[i].push_back(j);adj[j].push_back(i);assert(C[i][skip]!=C[j][skip]);}
  vector<W>cand;vector<vector<int>>nb;for(int z=0;z<729;z++){W w{};int v=z;for(int j=0;j<7;j++)if(j!=skip){w[j]=v%3;v/=3;}bool ok=true;vector<int>A;for(int i=0;i<99;i++){int d=hd(w,C[i],skip);if(d<2){ok=false;break;}if(d==2)A.push_back(i);}if(ok){cand.push_back(w);nb.push_back(A);}}
  potential+=cand.size();roots++;if(cand.empty())continue;
  array<unsigned char,99> dom;dom.fill(7);
  auto propagate=[&](auto &D,vector<int> q){for(size_t h=0;h<q.size();h++){int i=q[h];int b=D[i];for(int j:adj[i])if(D[j]&b){D[j]&=~b;if(!D[j])return false;if(__builtin_popcount(D[j])==1)q.push_back(j);}}return true;};
  // Every coloration can be globally relabeled so that an existing triangle
  // takes its original three labels. Anchor one triangle when present.
  vector<int>anchor;for(int i=0;i<99&&anchor.empty();i++)for(int j:adj[i])if(anchor.empty())for(int k:adj[j])if(k!=i&&find(adj[i].begin(),adj[i].end(),k)!=adj[i].end()){anchor={i,j,k};break;}
  if(anchor.empty())anchor={0};for(int v:anchor)dom[v]=1<<C[v][skip];assert(propagate(dom,anchor));
  vector<int>alive(cand.size());iota(alive.begin(),alive.end(),0);long long local=0;bool cap=false;
  auto dfs=[&](auto&&self,array<unsigned char,99> D,vector<int> A)->bool{
   ++total;if(++local>2000000){cap=true;return false;}
   vector<int>still;for(int a:A){int used=0;for(int j:nb[a])if(__builtin_popcount(D[j])==1)used|=D[j];if(used!=7)still.push_back(a);}
   if(still.empty()){prune++;return false;}
   int v=-1,deg=-1,s=4;for(int i=0;i<99;i++){int z=__builtin_popcount(D[i]);if(z>1&&(z<s||(z==s&&(int)adj[i].size()>deg))){v=i;s=z;deg=adj[i].size();}}
   if(v<0){leaves++;int a=still[0],used=0;for(int j:nb[a])used|=D[j];int col=__builtin_ctz((~used)&7);vector<W>ans=C;for(int i=0;i<99;i++)ans[i][skip]=__builtin_ctz(D[i]);W w=cand[a];w[skip]=col;ans.push_back(w);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(hd(ans[i],ans[j])>=3);ofstream f("ANSWER-recolor.txt");for(auto x:ans){for(int a:x)f<<a;f<<"\n";}return true;}
   // Try incumbent color first to find a nearby extension quickly.
   int mask=D[v],first=1<<C[v][skip];for(int b:{first,1,2,4}){if(!(mask&b))continue;mask^=b;auto E=D;E[v]=b;if(propagate(E,{v})&&self(self,E,still))return true;if(cap)return false;}return false;
  };
  if(dfs(dfs,dom,alive)){cout<<"FOUND 100 seed "<<av[arg]<<" skip "<<skip<<" nodes "<<local<<endl;return 0;}if(cap)unknown++;else checks++;
 }
 if(seen.size()%20==0)cout<<"seeds "<<seen.size()<<" checked "<<checks<<" unknown "<<unknown<<" nodes "<<total<<endl;
}
cout<<"DONE "<<seen.size()<<" unique seeds "<<roots<<" projections "<<potential<<" candidate additions "<<checks<<" exact nonempty "<<unknown<<" capped "<<total<<" coloring nodes "<<prune<<" early-pruned "<<leaves<<" viable leaves "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" seconds"<<endl;
}
