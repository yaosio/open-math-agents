#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct Node{int sid,id,g;vector<int> deps;};
vector<Node>A;vector<int> seen;int stamp=0;long long visits=0,capHits=0;
bool ancestor(int s,int t){
 if(s==t)return true;if(s<t)return false;
 stamp++;vector<int>q{s};seen[s]=stamp;int cnt=0;
 while(!q.empty()){
  int a=q.back();q.pop_back();if(++cnt>200000){capHits++;return true;}
  for(int b:A[a].deps){if(b==t){visits+=cnt;return true;}if(b<t||seen[b]==stamp)continue;seen[b]=stamp;q.push_back(b);}
 }
 visits+=cnt;return false;
}
int main(int argc,char**argv){
 ifstream f("forcing-dependency-graph.txt");int n,root;f>>n>>root;A.resize(n);seen.resize(n);map<pair<int,int>,int>idx;
 for(int i=0;i<n;i++){auto&r=A[i];int m;f>>r.sid>>r.id>>r.g>>m;r.deps.resize(m);for(int&a:r.deps){f>>a;assert(a<i);}idx[{r.sid,r.id}]=i;}
 vector<vector<int>>cand(n);long long rows=0;
 for(int a=1;a<argc;a++){ifstream g(argv[a]);string line;while(getline(g,line)){
  stringstream ss(line);string h,t,s;int sid,id,ss0,si;
  if(!(ss>>h>>t>>sid>>id>>s>>ss0>>si)||t!="target"||s!="source")continue;
  int x=idx.at({sid,id}),y=idx.at({ss0,si});if(x==y)continue;cand[x].push_back(y);rows++;
 }}
 vector<int>replace(n,-1);long long independent=0,chosen=0,groups=0;auto start=chrono::steady_clock::now();
 for(int t=0;t<n;t++)if(!cand[t].empty()){
  auto&v=cand[t];sort(v.begin(),v.end(),[&](int a,int b){return abs(a-t)<abs(b-t);});v.erase(unique(v.begin(),v.end()),v.end());
  for(int s:v){if(!ancestor(s,t)){replace[t]=s;independent++;groups+=A[t].g;chosen++;break;}}
 }
 cout<<"candidates "<<rows<<" independently safe targets "<<chosen<<" potential groups "<<groups<<" ancestor visits "<<visits<<" cap "<<capHits<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 // Topological cycle safety: if an edge through a substitution forms a back
 // edge, revert the active substitution responsible and restart.
 vector<int>state(n);vector<int>active;vector<int>next(n);
 long long cycles=0;
 for(;;){
  fill(state.begin(),state.end(),0);active.clear();active.push_back(root);state[root]=1;next[root]=0;int revert=-1;
  while(!active.empty()){
   int a=active.back();bool alt=replace[a]>=0;int m=alt?1:A[a].deps.size();
   if(next[a]>=m){state[a]=2;active.pop_back();continue;}
   int b=alt?replace[a]:A[a].deps[next[a]];next[a]++;
   if(state[b]==0){state[b]=1;next[b]=0;active.push_back(b);}
   else if(state[b]==1){
    for(auto it=active.rbegin();it!=active.rend();++it){if(replace[*it]>=0){revert=*it;break;}if(*it==b)break;}
    assert(revert>=0);break;
   }
  }
  if(revert<0)break;replace[revert]=-1;cycles++;
  if(cycles>10000){cerr<<"too many cycles"<<endl;return 1;}
 }
 long long before=0,after=0,live=0,used=0;
 for(int i=0;i<n;i++){before+=A[i].g;if(state[i]){live++;if(replace[i]>=0)used++;else after+=A[i].g;}}
 cout<<"cycle fallback "<<cycles<<" used substitutions "<<used<<" live "<<live<<" of "<<n<<" groups "<<before<<" -> "<<after<<" saved "<<before-after<<endl;
 for(int i=0;i<n;i++)if(state[i]&&replace[i]>=0)cout<<"use target "<<A[i].sid<<" "<<A[i].id<<" source "<<A[replace[i]].sid<<" "<<A[replace[i]].id<<" groups "<<A[i].g<<endl;
}
