// Exact partial-local exclusion for three-heavy U10 with uncovered mass51.
// Normalizes a full6 cell to unique rooted cap6 isometry when adjacent>=5,
// otherwise enumerates every size6 set containing 0. Covered fibers must
// each have two tail words; prune when any cannot have two.
// All remaining compatibility with heavy and covered fibers is relaxed.
#include<bits/stdc++.h>
using namespace std;using M=__uint128_t;
M full=(M(1)<<81)-1,A[81],B[81];int W[81][4];
int P[27][3],H[3]={0,4,8};
vector<int>U,O;int D[27][27];int t[12]; M pools[27],X[12];
long long nodes,local,rootcount,globalnodes,globalmatches; long long nodecap=0; bool aborted=false; long long extnodes=0; M allassigned[27]; bool found=false; vector<M> perfect;
int count(M m){return __builtin_popcountll((uint64_t)m)+__builtin_popcountll((uint64_t)(m>>64));}
int first(M m){uint64_t v=m;return v?__builtin_ctzll(v):64+__builtin_ctzll((uint64_t)(m>>64));}
M adjpool(M s){M q=full;while(s){int i=first(s);s^=M(1)<<i;q&=B[i];}return q;}
bool sevencap(M m){for(M p:perfect)if(count(m&p)>=7)return true;return false;}
bool paircap(M m){while(m){int i=first(m);m^=M(1)<<i;if(m&A[i])return true;}return false;}
template<class F>void en(M m,int k,M s,F&&f){if(aborted)return;if(k==0){f(s);return;}while(!aborted&&count(m)>=k){int i=first(m);m^=M(1)<<i;en(m&A[i],k-1,s|(M(1)<<i),f);}}
int capped_count(M m,int k,int limit){
 if(k==0)return 1;
 int r=0;while(count(m)>=k){int i=first(m);m^=M(1)<<i;r+=capped_count(m&A[i],k-1,limit-r);if(r>=limit)return limit;}
 return r;
}
int used;vector<array<int,81>> stabilizer;vector<array<int,81>> active_stab;map<M,vector<array<int,81>>> scache;
void setstab(M root){
 auto it=scache.find(root);if(it!=scache.end()){stabilizer=it->second;active_stab=stabilizer;return;}
 int o=first(root);array<int,4> pi{0,1,2,3};
 vector<array<int,81>> maps;
 do{for(int sign=0;sign<16;sign++)for(M z=root;z;z&=z-1){
  int a=first(z);array<int,81> m;
  for(int x=0;x<81;x++){int u=0;for(int k=0;k<4;k++){int v=(W[x][pi[k]]-W[o][pi[k]])*(sign>>k&1?2:1)+W[a][k];u=3*u+(v%3+3)%3;}m[x]=u;}
  M out=0;for(M q=root;q;q&=q-1)out|=M(1)<<m[first(q)];
  if(out==root)maps.push_back(m);
 }}while(next_permutation(pi.begin(),pi.end()));
 assert(!maps.empty());scache[root]=maps;stabilizer=move(maps);active_stab=stabilizer;
}
bool canonical_first(M s){for(auto &m:active_stab){M out=0;for(M q=s;q;q&=q-1)out|=M(1)<<m[first(q)];if(out<s)return false;}return true;}

int remaining_covered;
bool fullsearch(uint32_t todo,int rem){
 if(aborted)return false;extnodes++;if(nodecap&&nodes+extnodes>=nodecap){aborted=true;return false;}
 if(!todo){
  if(rem)return false;
  ofstream f("/tmp/a373-three-heavy-u12-answer.txt");for(int i=0;i<27;i++){M m=allassigned[i];while(m){int j=first(m);m^=M(1)<<j;for(int k=0;k<3;k++)f<<P[i][k];for(int k=0;k<4;k++)f<<W[j][k];f<<"\n";}}
  found=true;return true;
 }
 int nc=0,cap=0;
 for(int q:O)if(todo>>q&1){nc++;cap+=paircap(pools[q])?2:pools[q]?1:0;}
 if(rem<0||rem>cap)return false;
 int p=-1,best=INT_MAX;vector<pair<M,int>>dom;
 for(int q=0;q<27;q++)if(todo>>q&1){
  bool h=find(H,H+3,q)!=H+3;vector<pair<M,int>>cand;
  if(h){set<M>unique;for(M a:perfect){M m=a&pools[q];if(count(m)>=7)en(m,7,0,[&](M x){unique.insert(x);});}for(M x:unique)cand.push_back({x,0});}
  else{
   int c=paircap(pools[q])?2:pools[q]?1:0;int lo=max(0,rem-(cap-c)),hi=min(c,rem);
   for(int k=lo;k<=hi;k++)en(pools[q],k,0,[&](M x){if((int)cand.size()<=best)cand.push_back({x,k});});
  }
  if(cand.empty())return false;
  if((int)cand.size()<best){best=cand.size();p=q;dom=move(cand);}
 }
 assert(p>=0);
 M saved[27];copy(pools,pools+27,saved);
 for(auto [s,k]:dom){if(aborted)break;
  M compatible=adjpool(s);
  for(int q=0;q<27;q++)if(q!=p&&(todo>>q&1)){if(D[p][q]==1)pools[q]&=compatible;else if(D[p][q]==2)pools[q]&=~s;}
  allassigned[p]=s;
  if(fullsearch(todo^(1u<<p),rem-k))return true;
  copy(saved,saved+27,pools);
 }
 return false;
}

void dfs();
void assign(int i,M s){
 int p=U[i];M saved[27];copy(pools,pools+27,saved);
 M compatible=adjpool(s);
 for(int q=0;q<27;q++)if(q!=p){if(D[p][q]==1)pools[q]&=compatible;else if(D[p][q]==2)pools[q]&=~s;}
 bool ok=true;
 for(int j=0;j<12;j++)if(j!=i&&!(used>>j&1)&&count(pools[U[j]])<t[j]){ok=false;break;}
 
 
 if(ok){
 int cap=0;for(int q:O)cap+=paircap(pools[q])?2:pools[q]?1:0;
 if(cap<remaining_covered)ok=false;
 for(int q:H)if(!sevencap(pools[q]))ok=false;
 if(ok){used|=1<<i;X[i]=s;dfs();used^=1<<i;}
}
 copy(saved,saved+27,pools);
}
void dfs(){
 if(aborted)return;nodes++;if(nodecap&&nodes+extnodes>=nodecap){aborted=true;return;}
 if(used==4095){
 local++;for(int i=0;i<12;i++)allassigned[U[i]]=X[i];
 uint32_t todo=(1u<<27)-1;for(int q:U)todo^=1u<<q;
 if(fullsearch(todo,remaining_covered)){cout<<"ANSWER FOUND"<<endl;exit(0);}return;}
 int i=-1,bc=INT_MAX,bt=-1;
 for(int j=0;j<12;j++)if(!(used>>j&1)){
  bool edge=false;for(int k=0;k<12;k++)if((used>>k&1)&&D[U[j]][U[k]]==1){edge=true;break;}
  if(!edge)continue;
  int c=capped_count(pools[U[j]],t[j],bc==INT_MAX?bc:bc+1);if(c==0)return;
  if(c<bc||(c==bc&&t[j]>bt)){i=j;bc=c;bt=t[j];}
 }
 assert(i>=0);
 en(pools[U[i]],t[i],0,[&](M s){
 if(!canonical_first(s))return;
 auto saved=active_stab;active_stab.clear();
 for(auto &m:saved){M out=0;for(M q=s;q;q&=q-1)out|=M(1)<<m[first(q)];if(out==s)active_stab.push_back(m);}
 assert(!active_stab.empty());assign(i,s);active_stab=move(saved);
 });
}
int main(int ac,char**av){int mass=ac>1?atoi(av[1]):61;
 for(int i=0;i<81;i++){int z=i;for(int j=3;j>=0;j--){W[i][j]=z%3;z/=3;}}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int d=0;for(int k=0;k<4;k++)d+=W[i][k]!=W[j][k];if(d>=3)A[i]|=M(1)<<j;if(d>=2)B[i]|=M(1)<<j;}
 set<M> pset;
 en(A[0],8,1,[&](M s){for(int a=0;a<81;a++){M p=0;for(M z=s;z;z&=z-1){int v=first(z),u=0;for(int k=0;k<4;k++)u=3*u+(W[v][k]+W[a][k])%3;p|=M(1)<<u;}pset.insert(p);}});perfect.assign(pset.begin(),pset.end());assert(perfect.size()==72);
 for(int i=0;i<27;i++){int z=i;for(int j=2;j>=0;j--){P[i][j]=z%3;z/=3;}}
 for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int k=0;k<3;k++)D[i][j]+=P[i][k]!=P[j][k];
 for(int i=0;i<27;i++){bool heavy=find(H,H+3,i)!=H+3;bool uncovered=true;for(int h:H)if(D[i][h]<2)uncovered=false;if(uncovered)U.push_back(i);else if(!heavy)O.push_back(i);}
 assert(U.size()==12&&O.size()==12);
 M S=0;for(int i:{0,13,32,51,71,73})S|=M(1)<<i;
 string tag;int profile=0,no_norm=0;while(cin>>tag){assert(tag=="profile");for(int &a:t)cin>>a;assert(accumulate(t,t+12,0)==mass);remaining_covered=79-mass;
 int r=-1;
 int rscore=-1;
 for(int j=0;j<12;j++)if(t[j]==6){int score=0;bool eligible=false;for(int k=0;k<12;k++)if(D[U[j]][U[k]]==1){score+=10*t[k]+1;eligible|=(t[k]>=5);}if(eligible&&score>rscore){r=j;rscore=score;}}
 if(t[6]==6){bool elig=false;for(int k=0;k<12;k++)if(D[U[6]][U[k]]==1&&t[k]>=5)elig=true;if(elig)r=6;}bool norm=r>=0;
 if(!norm){no_norm++;for(int j=0;j<12;j++)if(t[j]==6){r=j;break;}}
 if(r<0){r=max_element(t,t+12)-t;}assert(t[r]==5||t[r]==6);used=0;fill(pools,pools+27,full);nodes=local=rootcount=extnodes=0;
 long long pilotnodes=0;
 if(norm){
  vector<int> cand={r};for(int j=0;j<12;j++)if(j!=r&&t[j]==6){for(int k=0;k<12;k++)if(D[U[j]][U[k]]==1&&t[k]>=5){cand.push_back(j);break;}}
  bool done=false;
  if(cand.size()>1)for(int cap:{8000,60000,250000}){if(done)break;for(int root:cand){
   nodecap=cap;aborted=false;used=0;fill(pools,pools+27,full);nodes=local=extnodes=0;rootcount++;
   setstab(S);assign(root,S);
   if(!aborted){done=true;break;}
   pilotnodes+=nodes+extnodes;
  }}
  if(!done){nodecap=0;aborted=false;used=0;fill(pools,pools+27,full);nodes=local=extnodes=0;rootcount++;setstab(S);assign(r,S);}
  nodecap=0;assert(!aborted);
 }else {
  auto reps=t[r]==6?vector<vector<int>>{{0,16,23,35,39,46},{0,14,25,35,37,58},{0,14,25,42,47,58},{0,25,44,48,59,64}}:vector<vector<int>>{{0,17,22,32,37},{0,16,23,35,58},{0,23,35,37,58},{0,17,39,46,58},{0,26,41,46,58}};
  int mx=t[r];vector<pair<int,int>>cand;
  for(int j=0;j<12;j++)if(t[j]==mx){int score=0;for(int k=0;k<12;k++)if(D[U[j]][U[k]]==1)score+=10*t[k]+1;cand.push_back({-score,j});}
  sort(cand.begin(),cand.end());
  auto runroot=[&](int r,long long cap){
   nodecap=cap;aborted=false;used=0;fill(pools,pools+27,full);nodes=local=extnodes=0;
   for(auto rr:reps){
    M s=0;for(int j:rr)s|=M(1)<<j;rootcount++;setstab(s);assign(r,s);if(aborted)break;
   }
   return !aborted;
  };
  bool done=false;
  if(cand.size()>1)for(auto [sc,r]:cand){if(runroot(r,20000)){done=true;break;}pilotnodes+=nodes+extnodes;}
  if(!done){bool exact=runroot(cand.front().second,0);assert(exact);}
  nodecap=0;assert(!aborted);
 }
 globalnodes+=nodes;globalmatches+=local;
 cout<<++profile<<" norm "<<norm<<" roots "<<rootcount<<" nodes "<<nodes<<" matches "<<local<<" extension nodes "<<extnodes<<" pilotnodes "<<pilotnodes<<endl;
 }
 cout<<"TOTAL "<<profile<<" nonunique-root "<<no_norm<<" nodes "<<globalnodes<<" matches "<<globalmatches<<endl;
}
