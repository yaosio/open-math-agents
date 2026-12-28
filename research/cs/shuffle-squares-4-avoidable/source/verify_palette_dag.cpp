// Independent explicit certificate: every forbidden factor is given with a
// literal split mask. Build a suffix trie and prove no infinite allowed walk.
#include <bits/stdc++.h>
using namespace std;
struct Node{int next[4]={-1,-1,-1,-1},link=0;bool terminal=false;};
struct Trie{
 vector<Node> a{Node()};
 void insert(const string&w){int v=0;for(char c:w){int i=c-'0';if(a[v].next[i]==-1){a[v].next[i]=a.size();a.emplace_back();}v=a[v].next[i];}a[v].terminal=true;}
 void finish(){deque<int>q;for(int c=0;c<4;c++){auto&t=a[0].next[c];if(t==-1)t=0;else q.push_back(t);}
  while(!q.empty()){int v=q.front();q.pop_front();a[v].terminal|=a[a[v].link].terminal;for(int c=0;c<4;c++){int t=a[v].next[c];if(t==-1)a[v].next[c]=a[a[v].link].next[c];else{a[t].link=a[a[v].link].next[c];q.push_back(t);}}}
 }
};
string normal(string w){array<char,4>seen{};char x='0';for(char&c:w){char&v=seen[c-'0'];if(!v)v=x++;c=v;}return w;}
bool validmask(const string&w,const string&m){if(w.empty()||w.size()!=m.size())return false;string a,b;for(int i=0;i<(int)w.size();i++){if(m[i]=='0')a+=w[i];else if(m[i]=='1')b+=w[i];else return false;}return a==b&&!a.empty();}
int main(int argc,char**argv){
 string root=argc>1?argv[1]:"/tmp";string wp=argc>2?argv[2]:root+"/shuffle4-all-witnesses.txt";
 unordered_map<string,string> masks;ifstream mf(wp);string w,m;
 while(mf>>w>>m){if(!validmask(w,m)){cerr<<"invalid witness"<<endl;return 2;}masks[w]=m;}
 if(masks.empty()){cerr<<"no witness data"<<endl;return 3;}cout<<"Verified literal masks "<<masks.size()<<endl;
 for(int p=0;p<65536;p++){
  string path=root+"/shuffle4-palette-"+to_string(p)+"-patterns.txt";ifstream f(path);if(!f)continue;
  Trie t;int patterns=0;
  while(f>>w){
   string q=normal(w);auto it=masks.find(q);if(it==masks.end()){reverse(q.begin(),q.end());q=normal(q);it=masks.find(q);if(it==masks.end()){cerr<<"missing witness "<<w<<endl;return 4;}m=it->second;reverse(m.begin(),m.end());}
   else m=it->second;
   if(!validmask(w,m)){cerr<<"relabel witness fail"<<endl;return 5;}t.insert(w);patterns++;
  }
  if(!patterns){cerr<<"empty file"<<endl;return 6;}t.finish();
  unordered_map<int,int> mapid;vector<int> keys;vector<array<int,4>> g;vector<int> initial;
  auto id=[&](int k){auto[it,first]=mapid.emplace(k,keys.size());if(first){keys.push_back(k);g.push_back({-1,-1,-1,-1});}return it->second;};
  for(int v=0;v<16;v++)if((p>>v)&1)initial.push_back(id(v));
  for(int i=0;i<(int)keys.size();i++){
   int v=keys[i]%16,s=keys[i]/16;
   for(int c=0;c<4;c++){int u=v^(1<<c),r=t.a[s].next[c];if((p>>u&1)&&!t.a[r].terminal){int j=id(16*r+u);g[i][c]=j;}}
  }
  int n=keys.size();vector<vector<int>> rev(n);vector<int>deg(n),rank(n);deque<int>q;
  for(int i=0;i<n;i++){for(int j:g[i])if(j>=0){rev[j].push_back(i);deg[i]++;}if(!deg[i])q.push_back(i);}
  int popped=0;while(!q.empty()){int i=q.front();q.pop_front();popped++;for(int j:rev[i]){rank[j]=max(rank[j],rank[i]+1);if(!--deg[j])q.push_back(j);}}
  if(popped!=n){cout<<p<<" cyclic "<<(n-popped)<<endl;return 7;}
  // Independent strict ranking check on every edge.
  for(int i=0;i<n;i++)for(int j:g[i])if(j>=0&&rank[i]<=rank[j]){cerr<<"bad rank"<<endl;return 8;}
  int best=0;for(int i:initial)best=max(best,rank[i]);
  cout<<"DAG "<<p<<" patterns "<<patterns<<" trie "<<t.a.size()<<" graph "<<n<<" maxlen "<<best<<endl;
 }
}
