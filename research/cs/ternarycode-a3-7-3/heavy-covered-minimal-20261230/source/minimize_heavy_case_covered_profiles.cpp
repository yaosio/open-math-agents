// Exact covered-occupancy profiles conditional on normalized heavy start.
// Enumerate all O12 profiles with <=3 missing positions and use MRV
// on four-dimensional tail cliques, enforcing actual prefix distances.
#include<bits/stdc++.h>
using namespace std;using M=__uint128_t;const M F=(M(1)<<81)-1;
int V[81][4],P[27][3],DP[27][27];M A[81],B[81];int H[3]={0,4,8};vector<int>O;int t[12];long long nodes=0;
int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(M x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
M adj(M x){M p=F;for(;x;x&=x-1)p&=B[first(x)];return p;}
int dc(M p,int k){if(!k)return 1;if(k==1)return pc(p);int n=0;for(M q=p;q;q&=q-1){int i=first(q);n+=pc((q^(M(1)<<i))&A[i]);}return n;}
template<class Fn>void en(M p,int k,M s,Fn&&fn){if(!k){fn(s);return;}while(pc(p)>=k){int j=first(p);M b=M(1)<<j;p^=b;en(p&A[j],k-1,s|b,fn);}}
bool dfs(array<M,12>&pool,int todo){
 nodes++;if(!todo)return true;int at=-1,best=INT_MAX;
 for(int i=0;i<12;i++)if(todo>>i&1){int n=dc(pool[i],t[i]);if(!n)return false;if(n<best)best=n,at=i;}
 bool ok=false;
 en(pool[at],t[at],0,[&](M s){if(ok)return;array<M,12>q=pool;M r=adj(s);
  for(int i=0;i<12;i++)if(i!=at&&(todo>>i&1)){int d=DP[O[at]][O[i]];if(d==1)q[i]&=r;else if(d==2)q[i]&=~s;}
  if(dfs(q,todo^(1<<at)))ok=true;
 });return ok;
}
int main(int ac,char**av){
 int mass=atoi(av[1]);assert(56<=mass&&mass<=58);int want=79-mass;
 for(int i=0;i<81;i++){int x=i;for(int j=3;j>=0;j--)V[i][j]=x%3,x/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int d=0;for(int k=0;k<4;k++)d+=V[i][k]!=V[j][k];if(d>=2)B[i]|=M(1)<<j;if(d>=3)A[i]|=M(1)<<j;}
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}
 for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int k=0;k<3;k++)DP[i][j]+=P[i][k]!=P[j][k];
 for(int i=0;i<27;i++)if(find(H,H+3,i)==H+3&&any_of(H,H+3,[&](int h){return DP[i][h]==1;}))O.push_back(i);
 assert(O.size()==12);
 ifstream f("../scratch-cache/heavy-triple-covered-capacity-s3-survivors.txt");string l;int cases=0;
 long long all=0,okall=0,cand=0,ok=0;
 cout<<"O order";for(int p:O)cout<<" "<<p;cout<<"\n";
 while(getline(f,l)){
  replace(l.begin(),l.end(),':',' ');istringstream s(l);string tag;int rmax,cmax;s>>tag>>rmax>>cmax;assert(tag=="case");
  if(cmax<want)continue;M hs[3]={};for(int j=0;j<3;j++)for(int k=0;k<7;k++){int b;s>>b;hs[j]|=M(1)<<b;}
  assert(!(hs[0]&hs[1])&&!(hs[0]&hs[2])&&!(hs[1]&hs[2]));
  M J[3]={adj(hs[0]),adj(hs[1]),adj(hs[2])};array<M,12>pool;
  for(int i=0;i<12;i++){pool[i]=F;for(int j=0;j<3;j++){int d=DP[O[i]][H[j]];if(d==1)pool[i]&=J[j];else if(d==2)pool[i]&=~hs[j];}}
  cand=ok=0;vector<array<int,12>> minimal,bad;
  auto dominated=[&](const array<int,12>&v){for(auto &x:minimal){bool yes=true;for(int i=0;i<12;i++)yes&=x[i]<=v[i];if(yes)return true;}return false;};
  auto profiles=[&](auto&&self,int i,int rem)->void{
   if(i==12){
    if(rem)return;int n=0;for(int j=0;j<12;j++)if(P[O[j]][0]==0)n+=t[j];if(n>rmax)return;cand++;
    array<int,12> orig;copy(t,t+12,orig.begin());if(dominated(orig)){bad.push_back(orig);return;}
    auto q=pool;if(dfs(q,4095)){ok++;return;}
    bad.push_back(orig);
    // Shrink failure to coordinatewise-minimal necessary occupancy.
    for(int i=0;i<12;i++)while(t[i]>0){t[i]--;q=pool;if(dfs(q,4095)){t[i]++;break;}}
    array<int,12> z;copy(t,t+12,z.begin());
    assert(!dominated(z));
    // Check strict local minimality and remove subsumed old witnesses.
    q=pool;assert(!dfs(q,4095));
    for(int i=0;i<12;i++)if(t[i]){t[i]--;q=pool;assert(dfs(q,4095));t[i]++;}
    minimal.erase(remove_if(minimal.begin(),minimal.end(),[&](auto&v){for(int i=0;i<12;i++)if(z[i]>v[i])return false;return true;}),minimal.end());
    minimal.push_back(z);copy(orig.begin(),orig.end(),t);
    return;
   }
   for(int k=0;k<=2&&k<=rem;k++){t[i]=2-k;self(self,i+1,rem-k);}
  };
  profiles(profiles,0,24-want);assert(ok>0);all+=cand;okall+=ok;
  for(auto &v:bad)assert(dominated(v));
  for(auto &v:minimal){cout<<"witness "<<cases;for(int x:v)cout<<" "<<x;cout<<"\n";}
  cout<<"minimal "<<cases<<" "<<minimal.size()<<"\n";
  cout<<"case "<<cases<<" candidates "<<cand<<" feasible "<<ok<<"\n";cases++;
 }
 assert(cases==(mass==56?3:mass==57?59:739));
 cout<<"TOTAL mass "<<mass<<" cases "<<cases<<" occupancy candidates "<<all<<" feasible "<<okall<<" infeasible "<<all-okall<<" nodes "<<nodes<<"\n";
}
