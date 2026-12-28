// Learn only explicitly valid shuffle-square obstructions from cycles in a finite suffix automaton.
#define main oldmain
#include "verify_projected_scc.cpp"
#undef main
struct ACNode{array<int,4> to;int fail=0;bool bad=false;ACNode(){to.fill(-1);}};
struct AC{
 vector<ACNode>a{ACNode()};
 void add(const string&w){int s=0;for(char c:w){int x=c-'0';if(a[s].to[x]<0){a[s].to[x]=a.size();a.emplace_back();}s=a[s].to[x];}a[s].bad=true;}
 void build(){queue<int>q;for(int c=0;c<4;c++){int s=a[0].to[c];if(s<0)a[0].to[c]=0;else q.push(s);}while(!q.empty()){int s=q.front();q.pop();a[s].bad|=a[a[s].fail].bad;for(int c=0;c<4;c++){int t=a[s].to[c];if(t<0)a[s].to[c]=a[a[s].fail].to[c];else{a[t].fail=a[a[s].fail].to[c];q.push(t);}}}}
};
string norm(string w){array<char,4>m{};char k='0';for(char&c:w){if(!m[c-'0'])m[c-'0']=k++;c=m[c-'0'];}return w;}
string canonfull(string w){string a=norm(w);reverse(w.begin(),w.end());return min(a,norm(w));}
bool fits_palette(const string&w,int palette){int p=0,possible=palette;for(char c:w){p^=1<<(c-'0');int next=0;for(int i=0;i<16;i++)if((possible>>i&1)&&(palette>>(i^p)&1))next|=1<<i;possible=next;if(!possible)return false;}return true;}
void addorbit(AC&ac,const string&w,int palette){array<int,4>p{0,1,2,3};do{string z=w;for(char&c:z)c='0'+p[c-'0'];if(fits_palette(z,palette))ac.add(z);reverse(z.begin(),z.end());if(fits_palette(z,palette))ac.add(z);}while(next_permutation(p.begin(),p.end()));}
struct Edge{int dest;char c;};
int main(int argc,char**argv){
 int palette=atoi(argv[1]),rounds=argc>2?atoi(argv[2]):20,cap=argc>3?atoi(argv[3]):2000000;mt19937 rng(12345);
 set<string>forbid;ifstream in("/tmp/shuffle4-forbidden-seed.txt");string w;while(in>>w)forbid.insert(canonfull(w));ifstream learned("/tmp/shuffle4-learned11.txt");while(learned>>w)forbid.insert(canonfull(w));
 for(int round=0;round<rounds;round++){
  AC ac;for(auto&w:forbid)addorbit(ac,w,palette);ac.build();
  if(ac.a.size()>5000000){cout<<"TRIE CAP "<<ac.a.size()<<endl;break;}
  unordered_map<int,int>mapid;vector<int>key;vector<array<int,4>>edges;
  auto id=[&](int k){auto[it,fresh]=mapid.emplace(k,key.size());if(fresh){key.push_back(k);edges.push_back({-1,-1,-1,-1});}return it->second;};
  for(int p=0;p<16;p++)if(palette>>p&1)id(p);
  for(int i=0;i<(int)key.size();i++){
   int v=key[i]%16,s=key[i]/16;
   for(int c=0;c<4;c++){int q=v^(1<<c),t=ac.a[s].to[c];if((palette>>q&1)&&!ac.a[t].bad){int z=id(16*t+q);edges[i][c]=z;}}
   if(key.size()>cap){cout<<"STATE CAP "<<key.size()<<endl;return 0;}
  }
  int N=key.size();vector<vector<int>>rev(N);vector<int>deg(N),dp(N);vector<char>live(N,1);deque<int>todo;
  for(int i=0;i<N;i++){for(int z:edges[i])if(z>=0){rev[z].push_back(i);deg[i]++;}if(!deg[i])todo.push_back(i);}
  while(!todo.empty()){int i=todo.front();todo.pop_front();if(!live[i])continue;live[i]=0;for(int z:rev[i])if(live[z]){dp[z]=max(dp[z],dp[i]+1);if(!--deg[z])todo.push_back(z);}}
  vector<int>L;for(int i=0;i<N;i++)if(live[i])L.push_back(i);
  cout<<"round "<<round<<" patterns "<<forbid.size()<<" AC "<<ac.a.size()<<" states "<<N<<" live "<<L.size()<<endl;
  if(L.empty()){cout<<"EXCLUDED palette "<<palette<<" maxpath "<<*max_element(dp.begin(),dp.end())<<endl;ofstream o("/tmp/shuffle4-cegar-cert-"+to_string(palette)+".txt");for(auto&w:forbid)o<<w<<"\n";return 0;}
  set<string>newp;vector<int>vis(N,-1),prev(N,-1),pos(N);int tries=200;
  for(int it=0;it<tries;it++){
   int v=L[rng()%L.size()];string run;
   for(int step=0;step<800;step++){
    if(vis[v]==it){
     string cyc=run.substr(pos[v]);if(cyc.empty())break;
     string x=cyc+cyc;bool found=false;
     // Only look for short genuine shuffle squares in the collision cycle.
     for(int n=16;n<=min(30,(int)x.size())&&!found;n+=2)for(int i=0;i+n<=(int)x.size();i++){
       int p=0;for(int j=i;j<i+n;j++)p^=1<<(x[j]-'0');if(p)continue;
       string y=canonfull(x.substr(i,n));if(!forbid.count(y)&&!newp.count(y)&&ss(y)){newp.insert(y);found=true;break;}
     }
     if(!found&&cyc.size()<=80)newp.insert(canonfull(x));
     break;
    }
    vis[v]=it;pos[v]=run.size();array<int,4>cs;int n=0;for(int c=0;c<4;c++)if(edges[v][c]>=0&&live[edges[v][c]])cs[n++]=c;
    if(!n){cerr<<"bad live"<<endl;return 2;}int c=cs[rng()%n];run+='0'+c;v=edges[v][c];
   }
  }
  size_t old=forbid.size();for(auto&w:newp)forbid.insert(w);cout<<"learned "<<forbid.size()-old<<endl;
  if(forbid.size()==old)break;
 }
}
