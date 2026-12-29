// Coordinate switching (Östergård, Switching codes and designs):
// swapping two symbols on any whole d=3 conflict component preserves code.
// For a fixed punctured tail and prospective new symbol, forced component
// choices are exact; no enumeration of 2^components switch assignments.
// Bounded BFS over exact valid 99 configurations, with full one-step
// extension tests per visited state. Heuristic cap not global.
#include<bits/stdc++.h>
using namespace std;constexpr int N=2187,T=729;int F[N][7],tail[N][7],value[7][T][3];unsigned packed[N];static uint8_t TD[T][T];int TT[T][6],parent[99];int pow3[7]={729,243,81,27,9,3,1};
int hd(int a,int b){unsigned x=packed[a]^packed[b];return __builtin_popcount((x|(x>>1))&0x5555);}
int root(int x){return parent[x]==x?x:parent[x]=root(parent[x]);}void join(int a,int b){a=root(a);b=root(b);if(a!=b)parent[a]=b;}
using Code=array<int,99>;struct Hash{size_t operator()(const Code&c)const{uint64_t h=0x9e3779b97f4a7c15ULL;for(int w:c)h=(h^w)*0x100000001b3ULL;return h;}};
unordered_set<Code,Hash>seen;vector<Code>Q;long long totalComp=0,nontrivial=0,extensionTrials=0,coveredProjections=0,allProjections=0;int maxComp=0,cap;mt19937 rng(20261229);

long long canonicalCalls=0,canonicalTrials=0,canonicalFallback=0;
Code normalize(Code code){
 ++canonicalCalls;int cnt[7][3]={};for(int w:code)for(int i=0;i<7;i++)cnt[i][F[w][i]]++;
 vector<array<int,3>>opts[7];array<int,3>p={0,1,2};vector<array<int,3>>perms;do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
 size_t total=1;for(int i=0;i<7;i++){
  vector<vector<int>>sig(3);for(int a=0;a<3;a++)sig[a].push_back(cnt[i][a]);
  bool ties=(cnt[i][0]==cnt[i][1]||cnt[i][0]==cnt[i][2]||cnt[i][1]==cnt[i][2]);
  if(ties){int T[7][3][3]={};for(int w:code)for(int j=0;j<7;j++)if(i!=j)T[j][F[w][i]][F[w][j]]++;
   for(int a=0;a<3;a++)for(int j=0;j<7;j++)if(i!=j){array<int,3>v{T[j][a][0],T[j][a][1],T[j][a][2]};sort(v.begin(),v.end());sig[a].insert(sig[a].end(),v.begin(),v.end());}}
  for(auto q:perms)if(sig[q[0]]<=sig[q[1]]&&sig[q[1]]<=sig[q[2]]){array<int,3>m;for(int k=0;k<3;k++)m[q[k]]=k;opts[i].push_back(m);}assert(!opts[i].empty());total*=opts[i].size();
 }
 if(total>256){canonicalFallback++;for(auto&v:opts)v.resize(1);}
 Code best;best.fill(INT_MAX);int map[7][3];
 auto rec=[&](auto&&self,int i)->void{if(i==7){canonicalTrials++;Code A;for(int n=0;n<99;n++){int z=0;for(int j=0;j<7;j++)z=3*z+map[j][F[code[n]][j]];A[n]=z;}sort(A.begin(),A.end());best=min(best,A);return;}for(auto&q:opts[i]){for(int a=0;a<3;a++)map[i][a]=q[a];self(self,i+1);}};rec(rec,0);return best;
}
void save(Code A,int extra){vector<int> B(A.begin(),A.end());B.push_back(extra);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(hd(B[i],B[j])>=3);ofstream f("/tmp/a373-ANSWER.txt");for(int w:B){for(int v:F[w])f<<v;f<<"\n";}cout<<"ANSWER VERIFIED"<<endl;exit(0);}
void process(const Code&code){
 int d[99][99];vector<Code>newcodes;
 for(int i=0;i<99;i++)for(int j=i+1;j<99;j++){d[i][j]=hd(code[i],code[j]);assert(d[i][j]>=3);}
 for(int i=0;i<7;i++){
  bool cover[T]={};for(int w:code){int x=tail[w][i];for(int t=0;t<T;t++)if(TD[x][t]<=1)cover[t]=true;}
  vector<int>holes;for(int t=0;t<T;t++)if(!cover[t])holes.push_back(t);allProjections++;if(holes.empty())coveredProjections++;
  for(int a=0;a<3;a++)for(int b=a+1;b<3;b++){
   int c=3-a-b;for(int x=0;x<99;x++)parent[x]=x;
   for(int x=0;x<99;x++)if(F[code[x]][i]==a||F[code[x]][i]==b)for(int y=x+1;y<99;y++)if(d[x][y]==3&&F[code[x]][i]!=F[code[y]][i]&&(F[code[y]][i]==a||F[code[y]][i]==b))join(x,y);
   vector<vector<int>>comp;int idx[99],where[99];fill(idx,idx+99,-1);fill(where,where+99,-1);
   for(int x=0;x<99;x++)if(F[code[x]][i]!=c){int r=root(x);if(idx[r]<0){idx[r]=comp.size();comp.emplace_back();}where[x]=idx[r];comp[idx[r]].push_back(x);}
   totalComp+=comp.size();maxComp=max(maxComp,(int)comp.size());if(comp.size()>1)nontrivial++;
   for(int t:holes)for(int s=0;s<3;s++){
    extensionTrials++;int force[99];fill(force,force+99,-1);bool ok=true;
    for(int x=0;x<99;x++)if(TD[t][tail[code[x]][i]]==2){int v=F[code[x]][i];if(v==c){if(s==c){ok=false;break;}}else if(s!=c){int need=(s==v);int k=where[x];if(force[k]>=0&&force[k]!=need){ok=false;break;}force[k]=need;}}
    if(ok){Code A=code;for(int x=0;x<99;x++)if(where[x]>=0&&force[where[x]]==1){int v=F[A[x]][i];A[x]+=(a+b-2*v)*pow3[i];}save(A,value[i][t][s]);}
   }
   // Generate each proper switch component; simultaneous subsets can be
   // reached by repeated single-component changes. To keep a bounded search,
   // choose a randomized frontier sample, not a claim of switch closure.
   if(comp.size()>1&&Q.size()<(size_t)cap)for(auto &C:comp){Code A=code;for(int x:C){int v=F[A[x]][i];A[x]+=(a+b-2*v)*pow3[i];}sort(A.begin(),A.end());if(!seen.count(A))newcodes.push_back(A);}
  }
 }
 shuffle(newcodes.begin(),newcodes.end(),rng);
 for(auto&A:newcodes){if(Q.size()>=(size_t)cap)break;auto Z=normalize(A);if(seen.insert(Z).second)Q.push_back(Z);}
}
int main(int argc,char**argv){cap=stoi(argv[1]);for(int i=0;i<N;i++){int z=i;for(int j=6;j>=0;j--){F[i][j]=z%3;packed[i]|=unsigned(z%3)<<(2*j);z/=3;}for(int j=0;j<7;j++){int t=0;for(int k=0;k<7;k++)if(k!=j)t=3*t+F[i][k];tail[i][j]=t;value[j][t][F[i][j]]=i;}}
 for(int t=0;t<T;t++){int q=t;for(int j=5;j>=0;j--)TT[t][j]=q%3,q/=3;}for(int i=0;i<T;i++)for(int j=0;j<T;j++)for(int k=0;k<6;k++)TD[i][j]+=TT[i][k]!=TT[j][k];
 int np;cin>>np;for(int i=0;i<np;i++){Code A;for(int&w:A)cin>>w;A=normalize(A);if(seen.insert(A).second)Q.push_back(A);}
 auto start=chrono::steady_clock::now();int i=0;for(;i<(int)Q.size();i++){Code A=Q[i];process(A);if(i%100==99)cout<<"processed "<<i+1<<" pool "<<Q.size()<<" nontrivial "<<nontrivial<<" max components "<<maxComp<<" covered projections "<<coveredProjections<<"/"<<allProjections<<" canonical "<<canonicalCalls<<" fallbacks "<<canonicalFallback<<" extension trials "<<extensionTrials<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
 cout<<"END "<<i<<" pool "<<Q.size()<<" components "<<totalComp<<" nontrivial "<<nontrivial<<" max components "<<maxComp<<" covered projections "<<coveredProjections<<"/"<<allProjections<<" canonical "<<canonicalCalls<<" canonical trials "<<canonicalTrials<<" fallbacks "<<canonicalFallback<<" exact extension trials "<<extensionTrials<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 ofstream f("/tmp/a373-anchor458-switched-99-codes.txt");f<<min(Q.size(),size_t(4000))<<"\n";for(size_t j=0;j<min(Q.size(),size_t(4000));j++){auto&A=Q[j];for(int w:A)f<<w<<" ";f<<"\n";}
}
