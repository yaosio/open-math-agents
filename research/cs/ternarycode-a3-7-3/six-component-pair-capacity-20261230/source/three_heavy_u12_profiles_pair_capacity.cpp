// Enumerate exact relaxed twelve-uncovered occupancy profiles with geometry,
// star, component and size5-neighbor restrictions. Canonical under prefix
// isometry stabilizer of {000,011,022}; independent of Python generator.
#include<bits/stdc++.h>
using namespace std;int P[27][3],D[27][27],H[]={0,4,8};vector<int>U;int N[12],C[12][12],t[12],n6[12],n5[12];vector<vector<int>> comps[4096];bool good[4096];
vector<array<int,12>>G,R;long long raw=0,all=0;vector<pair<int,int>>paths;
struct Guard {int p,q,cap;};vector<Guard> guards[4096];
struct PairGuard{int p,q,a,b;};vector<PairGuard> pairguards[4096];
vector<pair<int,int>> PT[27][27][3];
void makeguards(int m,const vector<int>&c,const array<int,12>&col){
 if(c.size()<2)return;
 vector<pair<int,int>> R,Q;vector<pair<int,int>> E;
 for(int i=0;i<12;i++)if(find(c.begin(),c.end(),i)==c.end()){
  int state[3]={0,0,0};
  for(int j:c)state[col[j]]=max(state[col[j]],3-D[U[i]][U[j]]);
  E.push_back({i,9*state[0]+3*state[1]+state[2]});
  int a[3];copy(state,state+3,a);sort(a,a+3);
  if(a[0]>=1&&a[1]==2){guards[m].push_back({i,-1,3});R.push_back({i,0});}
  if(a[0]==1&&a[1]==1&&a[2]==2){guards[m].push_back({i,-1,5});Q.push_back({i,find(state,state+3,2)-state});}
 }
 for(auto [i,x]:R)for(auto [j,y]:R)if(i<j&&D[U[i]][U[j]]<=2)guards[m].push_back({i,j,3});
 for(auto [i,x]:Q)for(auto [j,y]:Q)if(i<j&&x==y&&D[U[i]][U[j]]<=2)guards[m].push_back({i,j,9});
 for(auto [i,x]:E)for(auto [j,y]:E)if(i<j&&D[U[i]][U[j]]<=2)for(auto [a,b]:PT[x][y][D[U[i]][U[j]]])pairguards[m].push_back({i,j,a,b});
}
bool color(const vector<int>&c,int i,array<int,12>&col){
 if(i==(int)c.size())return true;
 int u=c[i],used=0;for(int j=0;j<i;j++)if(D[U[u]][U[c[j]]]<=2)used|=1<<col[c[j]];
 for(int k=0;k<3;k++)if(!(used>>k&1)){col[u]=k;if(color(c,i+1,col))return true;}
 return false;
}
void test(){
 all++;int mask6=0,mask5=0;
 for(int i=0;i<12;i++){if(t[i]==6)mask6|=1<<i;if(t[i]>=5)mask5|=1<<i;}
 if(!good[mask6])return;
 for(auto g:pairguards[mask6])if(t[g.p]>=g.a&&t[g.q]>=g.b)return;
 for(auto g:guards[mask6])if(t[g.p]+(g.q<0?0:t[g.q])>g.cap)return;
 if(accumulate(t,t+6,0)>33||accumulate(t+6,t+12,0)>33)return;
 int cyc[6]={0,1,3,2,4,5};
 for(int off:{0,6}){
  vector<int> gaps;for(int i=0;i<6;i++)if(t[off+cyc[i]]!=6)gaps.push_back(i);
  if(gaps.size()>=3)continue;
  if(gaps.size()!=2)return;
  int a=gaps[0],b=gaps[1],d=min(b-a,6-b+a),x=t[off+cyc[a]],y=t[off+cyc[b]];
  if(d<2||max(x,y)>4||(d!=3&&min(x,y)>3))return;
 }

 for(auto [b,m]:paths)if((mask5&b)&&(mask6&m)==m)return;
 for(int i=0;i<12;i++){
  int a=__builtin_popcount(N[i]&mask6),b=__builtin_popcount(N[i]&mask5);
  if(t[i]>=4&&t[i]+a>8)return;
  if(t[i]>=6&&b>3)return;
  if(t[i]>=5&&a>=1&&b>=6)return;
  if((t[i]>=6&&a>=2&&b>=4)||(t[i]>=5&&a>=3&&b>=4))return;
  if(t[i]==5)for(auto &c:comps[mask6]){int count=0;for(int j:c)count+=(N[i]>>j)&1;if(count>=3)return;}
 }
 raw++;array<int,12>s;copy(t,t+12,s.begin());
 for(auto &g:G){array<int,12>q;for(int i=0;i<12;i++)q[i]=t[g[i]];if(q<s)return;}
 R.push_back(s);
}
void dfs(int i,int d){if(i==12){if(!d)test();return;}for(int a=0;a<=min(d,6);a++){t[i]=6-a;dfs(i+1,d-a);}}
int main(int ac,char**av){
 int deficit=atoi(av[1]);
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--){P[i][j]=x%3;x/=3;}}
 for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int k=0;k<3;k++)D[i][j]+=P[i][k]!=P[j][k];
 for(int i=0;i<27;i++)if(all_of(begin(H),end(H),[&](int h){return D[i][h]>=2;}))U.push_back(i);
 assert(U.size()==12);
 ifstream ff("../scratch-cache/five-prefix-path-verify.log");string line;
 while(getline(ff,line)){istringstream q(line);string k;q>>k;if(k!="bad")continue;int a,b; q>>a;auto it=find(U.begin(),U.end(),a);if(it==U.end())continue;int bit=1<<(it-U.begin()),m=0,n=0;while(q>>b){auto jt=find(U.begin(),U.end(),b);if(jt!=U.end()){m|=1<<(jt-U.begin());n++;}}if(n==4)paths.push_back({bit,m});}
 cerr<<"local five-path templates "<<paths.size()<<endl;
 ifstream pf("../scratch-cache/six-component-pair-capacity.log");int count=0;
 while(getline(pf,line)){istringstream q(line);string k;q>>k;if(k!="bad")continue;int i,j,d,a,b;q>>i>>j>>d>>a>>b;PT[i][j][d].push_back({a,b});count++;}
 assert(count==354);

 for(int i=0;i<12;i++)for(int j=0;j<12;j++)if(D[U[i]][U[j]]==1)N[i]|=1<<j;
 for(int m=0;m<4096;m++){
  int q=m;good[m]=true;
  while(q){int u=__builtin_ctz(q);q^=1<<u;vector<int>c={u};for(size_t j=0;j<c.size();j++){int z=N[c[j]]&q;q^=z;while(z){int k=__builtin_ctz(z);z^=1<<k;c.push_back(k);}}comps[m].push_back(c);array<int,12>col{};if(!color(c,0,col))good[m]=false;else makeguards(m,c,col);}
 }
 vector<array<int,3>>P3;array<int,3>p={0,1,2};do{P3.push_back(p);}while(next_permutation(p.begin(),p.end()));
 for(auto &pi:P3)for(auto &a:P3)for(auto &b:P3)for(auto &c:P3){
  auto g=[&](int i){return 9*a[P[i][pi[0]]]+3*b[P[i][pi[1]]]+c[P[i][pi[2]]];};
  set<int>x;for(int h:H)x.insert(g(h));if(x!=set<int>{0,4,8})continue;
  array<int,12>m;for(int j=0;j<12;j++){m[j]=find(U.begin(),U.end(),g(U[j]))-U.begin();assert(m[j]<12);}G.push_back(m);
 }
 assert(G.size()==24);dfs(0,deficit);sort(R.begin(),R.end());assert(adjacent_find(R.begin(),R.end())==R.end());
 cout<<"profiles "<<deficit<<" "<<raw<<" "<<R.size()<<" all "<<all<<"\n";for(auto &s:R){cout<<"profile";for(int x:s)cout<<" "<<x;cout<<"\n";}
}
