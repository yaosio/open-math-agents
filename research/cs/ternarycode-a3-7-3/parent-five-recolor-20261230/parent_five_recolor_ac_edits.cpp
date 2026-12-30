// For an existing valid 99-word code, extend one 5-prefix and allow
// arbitrary changes of BOTH omitted trits on at most K parent words.
// Exact within edit budget for a fixed parent and extra projected vertex:
// choose added label, conflict against fixed-final labels forces an
// unmodified parent vertex to change. Arc-consistency propagates all
// forced domain removals; branch on all permitted colors of a mandatory edit.
// No global claim from failure, and capped subsearch remains UNKNOWN.
#include<bits/stdc++.h>
using namespace std;
int D[243][243], V[243][5], W[2187][7], maskok[3][9], P[99],base[100],lab[100],fixedv[100],nodes,cap;
vector<pair<int,int>> A[100];
vector<int> fixedlist;
bool capped=false;long long totalNodes=0;
int sup[3][512];
using Dom=array<uint16_t,100>;
bool ac(Dom &d,deque<int> Q){
 while(!Q.empty()){
  int u=Q.front();Q.pop_front();
  for(auto[v,k]:A[u]){
   uint16_t m=d[v]&sup[k][d[u]];
   if(!m)return false;
   if(m!=d[v]){d[v]=m;Q.push_back(v);}
  }
 }
 return true;
}
bool dfs(Dom d,int K,deque<int> Q){
 if(++nodes>cap){capped=true;return false;}
 if(!ac(d,Q))return false;
 int forced=0;
 for(int i=0;i<99;i++)forced+=!(d[i]>>base[i]&1);
 if(forced>K)return false;
 if(forced==K){
  deque<int> R;
  for(int i=0;i<99;i++)if((d[i]>>base[i]&1)&&d[i]!=(1<<base[i])){d[i]=1<<base[i];R.push_back(i);}
  if(!ac(d,R))return false;
 }
 int best=-1,bc=10,bd=-1;
 for(int i=0;i<99;i++)if(!(d[i]>>base[i]&1)){
  int c=__builtin_popcount((unsigned)d[i]);if(c==1)continue;
  int deg=A[i].size();if(c<bc||(c==bc&&deg>bd)){best=i;bc=c;bd=deg;}
 }
 if(best<0){
  for(int i=0;i<99;i++)lab[i]=(d[i]>>base[i]&1)?base[i]:__builtin_ctz((unsigned)d[i]);
  lab[99]=__builtin_ctz((unsigned)d[99]);
  for(int i=0;i<100;i++)for(auto[j,k]:A[i])assert(maskok[k][lab[i]]>>lab[j]&1);
  return true;
 }
 for(int m=d[best];m;m&=m-1){
  Dom e=d;e[best]=m&-m;
  if(dfs(e,K,{best}))return true;
  if(capped)return false;
 }
 return false;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;int K=stoi(argv[1]);cap=stoi(argv[2]);
 for(int i=0;i<243;i++){int z=i;for(int j=4;j>=0;j--){V[i][j]=z%3;z/=3;}}
 for(int i=0;i<243;i++)for(int j=0;j<243;j++){int d=0;for(int q=0;q<5;q++)d+=V[i][q]!=V[j][q];D[i][j]=d;}
 for(int i=0;i<2187;i++){int z=i;for(int j=6;j>=0;j--){W[i][j]=z%3;z/=3;}}
 for(int d=1;d<=2;d++)for(int x=0;x<9;x++)for(int y=0;y<9;y++)if(d+(x/3!=y/3)+(x%3!=y%3)>=3)maskok[d][x]|=1<<y;
 for(int d=1;d<=2;d++)for(int m=0;m<512;m++)for(int x=0;x<9;x++)if(m>>x&1)sup[d][m]|=maskok[d][x];
 int n,m,c;cin>>n>>m>>c;vector<array<int,99>>parents(n);vector<array<int,5>>T(m);for(auto &p:parents)for(auto &x:p)cin>>x;for(auto &t:T)for(auto &i:t)cin>>i;
 vector<array<int,3>>Z(c);for(auto &t:Z)for(auto &i:t)cin>>i;sort(Z.begin(),Z.end());
 long long tests=0,unk=0,roots=0,pruned=0,solved=0;int oldp=-1,oldt=-1;vector<int>omit;
 for(auto z:Z){
  int p=z[0],ti=z[1],x=z[2];if(p!=oldp||ti!=oldt){
   oldp=p;oldt=ti;omit.clear();for(int j=0;j<7;j++)if(find(T[ti].begin(),T[ti].end(),j)==T[ti].end())omit.push_back(j);assert(omit.size()==2);
   for(int i=0;i<99;i++){int w=parents[p][i],a=0;for(int j:T[ti])a=3*a+W[w][j];P[i]=a;base[i]=3*W[w][omit[0]]+W[w][omit[1]];A[i].clear();}
   for(int i=0;i<99;i++)for(int j=i+1;j<99;j++){int d=D[P[i]][P[j]];assert(d>0);if(d<=2){assert(maskok[d][base[i]]>>base[j]&1);A[i].push_back({j,d});A[j].push_back({i,d});}}
  }else for(int i=0;i<99;i++)if(!A[i].empty()&&A[i].back().first==99)A[i].pop_back();
  A[99].clear();for(int i=0;i<99;i++){int d=D[x][P[i]];assert(d>0);if(d<=2){A[i].push_back({99,d});A[99].push_back({i,d});}}
  tests++;array<pair<int,int>,9>cand;
  for(int a=0;a<9;a++){int bad=0;for(auto[v,d]:A[99])bad+=!(maskok[d][a]>>base[v]&1);cand[a]={bad,a};}
  sort(cand.begin(),cand.end());bool anyunknown=false;
  for(auto [bad,a]:cand){
   roots++;if(bad>K){pruned++;continue;}
   Dom dom;dom.fill(511);dom[99]=1<<a;nodes=0;capped=false;
   if(dfs(dom,K,{99})){
    vector<array<int,7>>ans;for(int i=0;i<100;i++){array<int,7>w;int v=i==99?x:P[i];for(int j=0;j<5;j++)w[T[ti][j]]=V[v][j];w[omit[0]]=lab[i]/3;w[omit[1]]=lab[i]%3;ans.push_back(w);}
    for(int i=0;i<100;i++)for(int j=i+1;j<100;j++){int d=0;for(int k=0;k<7;k++)d+=ans[i][k]!=ans[j][k];assert(d>=3);}
    ofstream o("/tmp/a373-parent-five-recolor-ANSWER.txt");for(auto w:ans){for(int k:w)o<<k;o<<"\n";}cout<<"ANSWER VERIFIED parent "<<p<<" projection "<<ti<<" prefix "<<x<<" edits "<<K<<endl;return 0;
   }
   totalNodes+=nodes;anyunknown|=capped;
  }
  unk+=anyunknown;solved+=!anyunknown;
  if(tests%10000==0)cout<<"tests "<<tests<<" closed "<<solved<<" unknown "<<unk<<" root pruned "<<pruned<<" nodes "<<totalNodes<<endl;
 }
 cout<<"END edit budget "<<K<<" tests "<<tests<<" roots "<<roots<<" pruned "<<pruned<<" closed "<<solved<<" unknown "<<unk<<" nodes "<<totalNodes<<endl;
}
