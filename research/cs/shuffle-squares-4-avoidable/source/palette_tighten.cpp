#define main oldmain
#include "verify_projected_scc.cpp"
#undef main
struct ANode{array<int,4>t;int f=0;bool bad=false;ANode(){t.fill(-1);}};
struct Trie{
 vector<ANode>a{ANode()};
 void add(const string&w){int v=0;for(char c:w){int x=c-'0';if(a[v].t[x]<0){a[v].t[x]=a.size();a.emplace_back();}v=a[v].t[x];}a[v].bad=true;}
 void build(){queue<int>q;for(int c=0;c<4;c++){int s=a[0].t[c];if(s<0)a[0].t[c]=0;else q.push(s);}while(!q.empty()){int v=q.front();q.pop();a[v].bad|=a[a[v].f].bad;for(int c=0;c<4;c++){int t=a[v].t[c];if(t<0)a[v].t[c]=a[a[v].f].t[c];else{a[t].f=a[a[v].f].t[c];q.push(t);}}}}
};
int main(int argc,char**argv){
 int P=atoi(argv[1]),rounds=argc>2?atoi(argv[2]):10;set<string>pat;ifstream f("/tmp/shuffle4-palette-"+to_string(P)+"-patterns.txt");string w;while(f>>w)pat.insert(w);
 vector<array<int,4>>syms;array<int,4>p{0,1,2,3};do{for(int a=0;a<16;a++){int q=0;for(int v=0;v<16;v++)if(P>>v&1){int z=a;for(int i=0;i<4;i++)if(v>>i&1)z^=1<<p[i];q|=1<<z;}if(q==P){syms.push_back(p);break;}}}while(next_permutation(p.begin(),p.end()));
 for(int it=0;it<rounds;it++){
  Trie t;for(auto&w:pat)t.add(w);t.build();unordered_map<int,int>ids;vector<int>keys,starts;vector<array<int,4>>g;auto id=[&](int k){auto [i,ad]=ids.emplace(k,keys.size());if(ad){keys.push_back(k);g.push_back({-1,-1,-1,-1});}return i->second;};
  for(int v=0;v<16;v++)if(P>>v&1)starts.push_back(id(v));
  for(int i=0;i<(int)keys.size();i++){int v=keys[i]%16,s=keys[i]/16;for(int c=0;c<4;c++){int u=v^(1<<c),r=t.a[s].t[c];if((P>>u&1)&&!t.a[r].bad){int j=id(16*r+u);g[i][c]=j;}}}
  int n=keys.size();vector<vector<int>>rev(n);vector<int>deg(n),rank(n);deque<int>q;
  for(int i=0;i<n;i++){for(int j:g[i])if(j>=0){rev[j].push_back(i);deg[i]++;}if(!deg[i])q.push_back(i);}
  int removed=0;while(!q.empty()){int i=q.front();q.pop_front();removed++;for(int j:rev[i]){rank[j]=max(rank[j],rank[i]+1);if(!--deg[j])q.push_back(j);}}
  if(removed!=n){cerr<<"not DAG"<<endl;return 1;}
  int i=*max_element(starts.begin(),starts.end(),[&](int a,int b){return rank[a]<rank[b];});int maxlen=rank[i];string x;
  while(rank[i]){bool found=false;for(int c=0;c<4;c++){int j=g[i][c];if(j>=0&&rank[j]+1==rank[i]){x+='0'+c;i=j;found=true;break;}}if(!found){cerr<<"rank fail"<<endl;return 2;}}
  cout<<P<<" round "<<it<<" patterns "<<pat.size()<<" graph "<<n<<" maxlen "<<maxlen<<endl;
  set<string>L;
  // Find all shortest ordinary square factors, guaranteed genuine.
  for(int k=1;k<=min(128,maxlen/2)&&L.empty();k++)for(int j=0;j+2*k<=maxlen;j++)if(x.compare(j,k,x,j+k,k)==0)L.insert(x.substr(j,2*k));
  // Look for short genuine queue squares if no ordinary square was found.
  if(L.empty())for(int k=2;k<=min(96,maxlen)&&L.empty();k+=2)for(int j=0;j+k<=maxlen;j++){int p=0;for(int a=j;a<j+k;a++)p^=1<<(x[a]-'0');if(!p&&ss(x.substr(j,k)))L.insert(x.substr(j,k));}
  if(L.empty()){cout<<"no short square in longest word "<<x<<endl;break;}
  size_t old=pat.size();for(auto&y:L)for(auto&a:syms){string z=y;for(char&c:z)c='0'+a[c-'0'];pat.insert(z);}
  cout<<"learned "<<pat.size()-old<<" length "<<L.begin()->size()<<endl;
  if(pat.size()==old){cerr<<"already forbidden"<<endl;return 3;}
  ofstream out("/tmp/shuffle4-palette-"+to_string(P)+"-tight.txt");for(auto&w:pat)out<<w<<"\n";
 }
}
