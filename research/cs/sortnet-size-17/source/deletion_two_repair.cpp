// Exact two-position repair search after deleting one gate. Counterexamples filter pairs;
 // any survivor is checked on every binary input and contributes its new witness.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int N=17,S=1<<N,NW=S/64,ALL=S-1,G=136;
struct Gate{int i,j,lo,hi,dx;};vector<Gate> gs;
int app(int x,int c){auto g=gs[c];return (x&g.lo)&&!(x&g.hi)?x^g.dx:x;}
bool sorted_state(int x){return !x||(x|(x-1))==ALL;}
int gid(int i,int j){for(int k=0;k<G;k++)if(gs[k].i==i&&gs[k].j==j)return k;abort();}
struct Mask{uint64_t a[3];};Mask full(){return {{~0ull,~0ull,255}};}bool empty(Mask a){return !(a.a[0]|a.a[1]|a.a[2]);}
void reduce(Mask&m,Mask q){for(int i=0;i<3;i++)m.a[i]&=q.a[i];}
array<array<uint64_t,NW>,N> pat;
int verify(vector<int>const&net){
 auto x=pat;for(int c:net){auto g=gs[c];for(int b=0;b<NW;b++){uint64_t a=x[g.i][b],z=x[g.j][b];x[g.i][b]=a&z;x[g.j][b]=a|z;}}
 for(int i=0;i<N-1;i++)for(int b=0;b<NW;b++){uint64_t q=x[i][b]&~x[i+1][b];if(q)return 64*b+__builtin_ctzll(q);}
 return -1;
}
int eval(int x,const vector<int>&net,int a=0,int b=1000){for(int k=a;k<min(b,(int)net.size());k++)x=app(x,net[k]);return x;}
struct Cache{
 vector<vector<uint8_t>> good;
 vector<unordered_map<int,Mask>> cache;
 long long count=0;
 Cache(vector<int>const&net){int l=net.size();good.assign(l+1,vector<uint8_t>(S));cache.resize(l+1);for(int x=0;x<S;x++)good[l][x]=sorted_state(x);for(int k=l-1;k>=0;k--)for(int x=0;x<S;x++)good[k][x]=good[k+1][app(x,net[k])];}
 Mask get(int k,int x){auto &m=cache[k];auto i=m.find(x);if(i!=m.end())return i->second;Mask q={{0,0,0}};for(int c=0;c<G;c++)if(good[k][app(x,c)])q.a[c/64]|=1ull<<(c%64);count++;m.emplace(x,q);return q;}
};
int main(int argc,char**argv){
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)gs.push_back({i,j,1<<i,1<<j,(1<<i)|(1<<j)});
 for(int x=0;x<S;x++)for(int i=0;i<N;i++)if(x>>i&1)pat[i][x/64]|=1ull<<(x%64);
 if(argc<3)return 2;ifstream f(argv[1]);int i,j;vector<int>old;while(f>>i>>j)old.push_back(gid(i,j));assert(verify(old)<0);
 int maxdel=atoi(argv[2]);double maxsecs=argc>3?atof(argv[3]):60;
 vector<pair<int,int>>ds;
 for(int d=0;d<(int)old.size();d++){auto n=old;n.erase(n.begin()+d);Cache ca(n);ds.push_back({(int)count(ca.good[0].begin(),ca.good[0].end(),0),d});}
 sort(ds.begin(),ds.end());long long total=0,totfull=0,tcaps=0;
 for(int di=0;di<min(maxdel,(int)ds.size());di++){
  auto [badcount,d]=ds[di];auto net=old;net.erase(net.begin()+d);Cache ca(net);int l=net.size();
  vector<int>w;array<bool,N+1>seen{};unordered_map<int,int>out_seen;
  // Diverse exact failed inputs, one by Hamming weight and one per output state.
  for(int x=0;x<S;x++)if(!ca.good[0][x]){int y=eval(x,net);int wt=__builtin_popcount((unsigned)x);if(!seen[wt]||!out_seen.count(y)){w.push_back(x);out_seen[y]=x;seen[wt]=1;if(w.size()>=48)break;}}
  assert(!w.empty());vector<uint8_t>in(S);for(int x:w)in[x]=1;
  long long tested=0,fullchecks=0;bool capped=false;auto begin=chrono::steady_clock::now();
  for(int p=0;p<l-1&&!capped;p++){
   vector<vector<int>> st(G);
   for(int x:w){int v=eval(x,net,0,p);for(int c=0;c<G;c++)st[c].push_back(app(v,c));}
   for(int q=p+1;q<l&&!capped;q++){
    for(int c=0;c<G;c++){
     Mask m=full();for(int x:st[c]){reduce(m,ca.get(q+1,x));if(empty(m))break;}
     tested++;
     while(!empty(m)){
      int cc=-1;for(int k=0;k<3;k++)if(m.a[k]){cc=k*64+__builtin_ctzll(m.a[k]);break;}assert(cc>=0);
      auto cand=net;cand[p]=c;cand[q]=cc;
      int x=verify(cand);fullchecks++;
      if(x<0){ofstream o("certificates/found-deletion-two-repair.txt");o<<"sort 17\n";for(int a:cand)o<<gs[a].i<<" "<<gs[a].j<<"\n";cout<<"FOUND deletion "<<d<<" replacements "<<p<<" "<<q<<" "<<gs[c].i<<","<<gs[c].j<<" "<<gs[cc].i<<","<<gs[cc].j<<"\n";return 0;}
      // All existing witnesses passed by construction, so this is genuinely new.
      assert(!in[x]);in[x]=1;w.push_back(x);
      int bp=eval(x,net,0,p);for(int a=0;a<G;a++)st[a].push_back(eval(app(bp,a),net,p+1,q));
      reduce(m,ca.get(q+1,st[c].back()));assert(!(m.a[cc/64]>>(cc%64)&1));
     }
     if(tested%10000==0&&chrono::duration<double>(chrono::steady_clock::now()-begin).count()>maxsecs){capped=true;break;}
    }
    if(q<l-1)for(auto &v:st)for(int &x:v)x=app(x,net[q]);
   }
  }
  total+=tested;totfull+=fullchecks;tcaps+=capped;
  cout<<"d="<<d<<" bad="<<badcount<<" "<<(capped?"CAP":"NO")<<" pairs_first_gate="<<tested<<" full="<<fullchecks<<" witnesses="<<w.size()<<" cached="<<ca.count<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<"\n"<<flush;
 }
 cout<<"summary tested="<<total<<" full="<<totfull<<" capped="<<tcaps<<"\n";
}
