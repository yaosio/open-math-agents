// For an existing valid 99-word code, extend one 5-prefix and allow
// arbitrary changes of BOTH omitted trits on at most K parent words.
// Exact within edit budget for a fixed parent and extra projected vertex:
// choose added label, conflict against fixed-final labels forces an
// unmodified parent vertex to change. Branch on all its permitted labels.
// No global claim from failure, and capped subsearch remains UNKNOWN.
#include<bits/stdc++.h>
using namespace std;
int D[243][243], V[243][5], W[2187][7], maskok[3][9], P[99],base[100],lab[100],fixedv[100],nodes,cap;
vector<pair<int,int>> A[100];
vector<int> fixedlist;
bool capped=false;long long totalNodes=0;
using U=__uint128_t;using Dom=array<uint16_t,100>;
U block[100][9];int sup[3][512];
int pop(U q){return __builtin_popcountll((uint64_t)q)+__builtin_popcountll((uint64_t)(q>>64));}
int low(U q){uint64_t x=q;return x?__builtin_ctzll(x):64+__builtin_ctzll((uint64_t)(q>>64));}
bool dfs(Dom dom,U fixed,U forced,int k){
 if(++nodes>cap){capped=true;return false;}
 // Union-budget closure and pairwise arc consistency on mandatory edits only.
 bool again=true;
 while(again){
  again=false;int cnt=pop(forced);if(cnt>k)return false;
  for(U q=forced;q;q&=q-1){
   int v=low(q);int keep=0;U common=~U(0);
   for(int m=dom[v];m;m&=m-1){int a=__builtin_ctz((unsigned)m);U extra=block[v][a]&~fixed&~forced;if(cnt+pop(extra)>k)continue;keep|=1<<a;common&=extra;}
   if(!keep)return false;if(keep!=dom[v]){dom[v]=keep;again=true;}
   if(common){for(U r=common;r;r&=r-1){int w=low(r);dom[w]&=~(1<<base[w]);if(!dom[w])return false;}forced|=common;again=true;break;}
   for(auto[w,d]:A[v])if((forced>>w)&1){
    int a=dom[v]&sup[d][dom[w]],b=dom[w]&sup[d][dom[v]];
    if(!a||!b)return false;
    if(a!=dom[v]||b!=dom[w]){dom[v]=a;dom[w]=b;again=true;}
   }
  }
 }
 if(!forced)return true;
 int v=-1,bc=10,bd=-1;
 for(U q=forced;q;q&=q-1){int w=low(q),c=__builtin_popcount((unsigned)dom[w]),d=A[w].size();if(c<bc||(c==bc&&d>bd))v=w,bc=c,bd=d;}
 U f2=fixed|(U(1)<<v);U q2=forced&~(U(1)<<v);
 // Prefer labels requiring fewer new edits, without deleting any valid label.
 vector<pair<int,int>> opts;for(int m=dom[v];m;m&=m-1){int a=__builtin_ctz((unsigned)m);opts.push_back({pop(block[v][a]&~f2&~q2),a});}sort(opts.begin(),opts.end());
 for(auto[c,a]:opts){
  Dom e=dom;U q=q2;bool ok=true;lab[v]=a;e[v]=1<<a;
  for(auto[w,d]:A[v])if(!((f2>>w)&1)){e[w]&=maskok[d][a];if(!e[w]){ok=false;break;}if(!(e[w]>>base[w]&1))q|=U(1)<<w;}
  if(ok&&dfs(e,f2,q,k-1))return true;
  if(capped)break;
 }
 lab[v]=base[v];return false;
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
 long long tests=0,unk=0,roots=0,pruned=0,solved=0;int oldp=-1,oldt=-1;vector<int>omit;ofstream unknownfile("/tmp/a373-parent-five-budget-unknown.txt");
 for(auto z:Z){
  int p=z[0],ti=z[1],x=z[2];if(p!=oldp||ti!=oldt){
   oldp=p;oldt=ti;omit.clear();for(int j=0;j<7;j++)if(find(T[ti].begin(),T[ti].end(),j)==T[ti].end())omit.push_back(j);assert(omit.size()==2);
   for(int i=0;i<99;i++){int w=parents[p][i],a=0;for(int j:T[ti])a=3*a+W[w][j];P[i]=a;base[i]=3*W[w][omit[0]]+W[w][omit[1]];A[i].clear();}
   for(int i=0;i<99;i++)for(int j=i+1;j<99;j++){int d=D[P[i]][P[j]];assert(d>0);if(d<=2){assert(maskok[d][base[i]]>>base[j]&1);A[i].push_back({j,d});A[j].push_back({i,d});}}
  }else for(int i=0;i<99;i++)if(!A[i].empty()&&A[i].back().first==99)A[i].pop_back();
  A[99].clear();for(int i=0;i<99;i++){int d=D[x][P[i]];assert(d>0);if(d<=2){A[i].push_back({99,d});A[99].push_back({i,d});}}
  for(int i=0;i<100;i++)for(int a=0;a<9;a++){block[i][a]=0;for(auto[w,d]:A[i])if(w!=99&&!(maskok[d][a]>>base[w]&1))block[i][a]|=U(1)<<w;}
  tests++;array<pair<int,int>,9>cand;
  for(int a=0;a<9;a++){int bad=0;for(auto[v,d]:A[99])bad+=!(maskok[d][a]>>base[v]&1);cand[a]={bad,a};}
  sort(cand.begin(),cand.end());bool anyunknown=false;
  for(auto [bad,a]:cand){
   roots++;if(bad>K){pruned++;continue;}
   copy(base,base+99,lab);lab[99]=a;nodes=0;capped=false;Dom dom;dom.fill(511);dom[99]=1<<a;for(auto[w,d]:A[99])dom[w]&=maskok[d][a];
   if(dfs(dom,U(1)<<99,block[99][a],K)){
    vector<array<int,7>>ans;for(int i=0;i<100;i++){array<int,7>w;int v=i==99?x:P[i];for(int j=0;j<5;j++)w[T[ti][j]]=V[v][j];w[omit[0]]=lab[i]/3;w[omit[1]]=lab[i]%3;ans.push_back(w);}
    for(int i=0;i<100;i++)for(int j=i+1;j<100;j++){int d=0;for(int k=0;k<7;k++)d+=ans[i][k]!=ans[j][k];assert(d>=3);}
    ofstream o("/tmp/a373-parent-five-recolor-ANSWER.txt");for(auto w:ans){for(int k:w)o<<k;o<<"\n";}cout<<"ANSWER VERIFIED parent "<<p<<" projection "<<ti<<" prefix "<<x<<" edits "<<K<<endl;return 0;
   }
   totalNodes+=nodes;anyunknown|=capped;
  }
  unk+=anyunknown;solved+=!anyunknown;if(anyunknown)unknownfile<<p<<" "<<ti<<" "<<x<<"\n";
  if(tests%10000==0)cout<<"tests "<<tests<<" closed "<<solved<<" unknown "<<unk<<" root pruned "<<pruned<<" nodes "<<totalNodes<<endl;
 }
 cout<<"END edit budget "<<K<<" tests "<<tests<<" roots "<<roots<<" pruned "<<pruned<<" closed "<<solved<<" unknown "<<unk<<" nodes "<<totalNodes<<endl;
}
