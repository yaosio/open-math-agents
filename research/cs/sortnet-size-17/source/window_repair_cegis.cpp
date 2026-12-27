// Exact local shortening of a comparator network, using distance to fixed suffix acceptance.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;constexpr int N=17, S=1<<N, ALL=S-1, G=136;
struct Gate{int i,j,low,high,toggle;}; vector<Gate> gates;
int app(int x,int c){auto g=gates[c];return (x&g.low)&&!(x&g.high)?x^g.toggle:x;}
bool sorted_state(int x){return (x|(x-1))==ALL || x==0;}  // contiguous 1s at high bits; separate zero
vector<int> net,ans;
vector<vector<int>> prefix;
vector<vector<uint8_t>> good;
array<uint8_t,S> D;
struct Mask{uint64_t x[3];};
array<Mask,S> allowed,onegood;
Mask full(){return {~0ull,~0ull,(1ull<<(G-128))-1};}
void intersect(Mask&a,Mask b){for(int i=0;i<3;i++)a.x[i]&=b.x[i];}
bool empty(Mask a){return !(a.x[0]|a.x[1]|a.x[2]);}
void init(){for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)gates.push_back({i,j,1<<i,1<<j,(1<<i)|(1<<j)});assert(gates.size()==G);}
int id(int i,int j){for(int k=0;k<G;k++)if(gates[k].i==i&&gates[k].j==j)return k;abort();}
void build(){
 int l=net.size();prefix.resize(l+1);prefix[0].resize(S);iota(prefix[0].begin(),prefix[0].end(),0);
 for(int k=0;k<l;k++){auto v=prefix[k];for(int&x:v)x=app(x,net[k]);sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());prefix[k+1]=move(v);}
 good.assign(l+1,vector<uint8_t>(S));
 for(int x=0;x<S;x++)good[l][x]=sorted_state(x);
 for(int k=l-1;k>=0;k--)for(int x=0;x<S;x++)good[k][x]=good[k+1][app(x,net[k])];
 for(int x=0;x<S;x++)assert(good[0][x]);cout<<"baseline exact all "<<S<<" inputs, size "<<l<<"\n";
}
void distances(int end){
 // Numeric order is strictly increased by every effective comparison on a Boolean state.
 for(int x=S-1;x>=0;x--){
  allowed[x]={{0,0,0}};
  if(good[end][x]){D[x]=0;continue;}
  uint8_t d=255;for(int i=0;i<N;i++)if(x>>i&1)for(int j=i+1;j<N;j++)if(!(x>>j&1)){int y=x^(1<<i)^(1<<j);d=min(d,uint8_t(D[y]+1));}
  D[x]=d;assert(d!=255);
  for(int c=0;c<G;c++){int y=app(x,c);if(y!=x&&D[y]+1==d)allowed[x].x[c/64]|=1ull<<(c%64);}
 }
 for(int x=0;x<S;x++){onegood[x]={{0,0,0}};for(int c=0;c<G;c++)if(!D[app(x,c)])onegood[x].x[c/64]|=1ull<<(c%64);}
}
struct VHash{size_t operator()(vector<int> const&v)const{uint64_t h=0x9e3779b97f4a7c15ull;for(unsigned x:v)h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);return h;}};
vector<unordered_set<vector<int>,VHash>> memo;
long long nodes,cap,distcut,critcut,memohit,candcut,dupcut;bool capped;
vector<int> apply_set(vector<int>const&v,int c,bool &effect){
 vector<int>w;w.reserve(v.size());effect=false;
 for(int x:v){int y=app(x,c);effect|=y!=x;w.push_back(y);}
 sort(w.begin(),w.end());w.erase(unique(w.begin(),w.end()),w.end());
 // globally sorted states stay sorted under ALL gates and therefore can be dropped safely.
 w.erase(remove_if(w.begin(),w.end(),sorted_state),w.end());return w;
}
bool dfs(vector<int>const&v,int rem){
 if(++nodes>cap){capped=true;return false;}
 int maxd=0;Mask candidates=full();for(int x:v){int d=D[x];maxd=max(maxd,d);if(d>rem){distcut++;return false;}if(d==rem&&d>0){intersect(candidates,allowed[x]);if(empty(candidates)){critcut++;return false;}}}
 if(maxd==0)return true;if(rem==0)return false;
 if(rem==1){
  for(int x:v){intersect(candidates,onegood[x]);if(empty(candidates)){critcut++;return false;}}
  for(int q=0;q<3;q++)if(candidates.x[q]){ans.push_back(q*64+__builtin_ctzll(candidates.x[q]));return true;}
  return false;
 }
 if(rem==2){
  for(int c=0;c<G;c++)if(candidates.x[c/64]>>(c%64)&1){
   Mask m=full();for(int x:v){intersect(m,onegood[app(x,c)]);if(empty(m))break;}
   if(empty(m)){candcut++;continue;}
   for(int q=0;q<3;q++)if(m.x[q]){ans.push_back(c);ans.push_back(q*64+__builtin_ctzll(m.x[q]));return true;}
  }
  return false;
 }
 if(memo[rem].count(v)){memohit++;return false;}
 // Comparator ordering by exact sum of distances, not a pruning assumption.
 struct Move{int c,score;vector<int>w;};vector<Move> m;
 unordered_set<vector<int>,VHash> seen;
 for(int c=0;c<G;c++)if(candidates.x[c/64]>>(c%64)&1){
  int score=0;bool effect=false,ok=true;for(int x:v){int y=app(x,c);if(D[y]>rem-1){ok=false;break;}effect|=y!=x;score+=D[y];}
  if(!ok){candcut++;continue;}if(!effect)continue;
  if(rem==1){ans.push_back(c);return true;}
  auto w=apply_set(v,c,effect);if(!seen.insert(w).second){dupcut++;continue;}
  m.push_back({c,score,move(w)});
 }
 sort(m.begin(),m.end(),[](auto const&a,auto const&b){return a.score<b.score;});
 for(auto &x:m){ans.push_back(x.c);if(dfs(x.w,rem-1))return true;ans.pop_back();if(capped)return false;}
 memo[rem].insert(v);return false;
}
vector<int> initial_witness(vector<int>const&v){
 vector<int>x;for(int w:v)if(D[w])x.push_back(w);
 auto pc=[](Mask m){return __builtin_popcountll(m.x[0])+__builtin_popcountll(m.x[1])+__builtin_popcountll(m.x[2]);};
 sort(x.begin(),x.end(),[&](int a,int b){if(D[a]!=D[b])return D[a]>D[b];return pc(allowed[a])<pc(allowed[b]);});
 vector<int> out;bool seen[N+1]={};for(int w:x){int k=__builtin_popcount((unsigned)w);if(!seen[k]){seen[k]=1;out.push_back(w);}}
 for(int w:x){if(out.size()>=32)break;if(find(out.begin(),out.end(),w)==out.end())out.push_back(w);}
 sort(out.begin(),out.end());return out;
}
bool cegis(vector<int>const&v,int rem,int end,int&iters,int&wn){
 vector<int> w=initial_witness(v);long long spent=0,orig=cap;
 for(iters=1;iters<=128;iters++){
  memo.clear();memo.resize(rem+1);ans.clear();nodes=0;cap=max(1ll,orig-spent);capped=false;
  bool ok=dfs(w,rem);spent+=nodes;
  if(capped||spent>orig){capped=true;nodes=spent;cap=orig;wn=w.size();return false;}
  if(!ok){nodes=spent;cap=orig;wn=w.size();return false;}
  vector<pair<int,int>>fail;for(int x:v){int y=x;for(int c:ans)y=app(y,c);if(!good[end][y])fail.push_back({D[y],x});}
  if(fail.empty()){nodes=spent;cap=orig;wn=w.size();return true;}
  sort(fail.begin(),fail.end(),greater<pair<int,int>>());
  bool seen[N+1]={};int added=0;for(auto [d,x]:fail){int k=__builtin_popcount((unsigned)x);if(!seen[k]){seen[k]=true;w.push_back(x);added++;}}
  for(auto [d,x]:fail){if(added>=32)break;if(find(w.begin(),w.end(),x)==w.end()){w.push_back(x);added++;}}
  sort(w.begin(),w.end());w.erase(unique(w.begin(),w.end()),w.end());assert(added);
 }
 capped=true;nodes=spent;cap=orig;wn=w.size();return false;
}
int main(int argc,char**argv){
 init();if(argc<5){cerr<<"usage seed minwindow maxwindow nodecap [shrink=1]\n";return 2;}ifstream f(argv[1]);int i,j;while(f>>i>>j)net.push_back(id(i,j));int minw=atoi(argv[2]),maxw=atoi(argv[3]);cap=atoll(argv[4]);int shrink=argc>5?atoi(argv[5]):1;build();int found=0,closed=0,caps=0;
 for(int end=1;end<=(int)net.size();end++){
  if(end<minw)continue;distances(end);
  for(int len=minw;len<=maxw&&len<=end;len++){
   int start=end-len,rem=len-shrink;if(rem<0)continue;auto v=prefix[start];v.erase(remove_if(v.begin(),v.end(),sorted_state),v.end());
   auto before=chrono::steady_clock::now();memo.clear();memo.resize(rem+1);nodes=distcut=critcut=memohit=candcut=dupcut=0;capped=false;ans.clear();
   int initial=0;for(int x:v)initial=max(initial,(int)D[x]);
   int it=0,wn=0;bool success=cegis(v,rem,end,it,wn);
   auto ms=chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now()-before).count();
   cout<<start<<","<<end<<" old="<<len<<" target="<<rem<<" states="<<v.size()<<" maxd="<<initial<<" "<<(success?"FOUND":capped?"CAP":"NO")<<" nodes="<<nodes<<" dist="<<distcut<<" crit="<<critcut<<" cand="<<candcut<<" memo="<<memohit<<" dup="<<dupcut<<" it="<<it<<" witnesses="<<wn<<" ms="<<ms<<"\n"<<flush;
   if(success){
    vector<int>newnet(net.begin(),net.begin()+start);newnet.insert(newnet.end(),ans.begin(),ans.end());newnet.insert(newnet.end(),net.begin()+end,net.end());
    for(int x=0;x<S;x++){int y=x;for(int c:newnet)y=app(y,c);assert(sorted_state(y));}
    ofstream out("certificates/found-"+to_string(newnet.size())+".txt");out<<"sort 17\n";for(int c:newnet)out<<gates[c].i<<" "<<gates[c].j<<"\n";return 0;
   }else if(capped)caps++;else closed++;
  }
 }
 cout<<"summary closed="<<closed<<" capped="<<caps<<" found="<<found<<"\n";
}
