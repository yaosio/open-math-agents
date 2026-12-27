#include <bits/stdc++.h>
using namespace std;
using U=uint16_t;
struct Opt{U mask,local;};
struct State{array<U,21> cover{};array<uint8_t,21> used{};};
int n,G[21],P[21],cap[21],s[21],F=1|2|4|16|256,tri[21][21][3],mult[21];
vector<Opt> opt[21];
vector<vector<U>> cross[21][21];
int asg[21];
uint64_t nodes,leaves,capnodes=3000000,prunes;
bool capped,found;
inline int pop(U x){return __builtin_popcount((unsigned)x);}
U xorMask(U a,U b){U c=0;for(unsigned x=a;x;x&=x-1)for(unsigned y=b;y;y&=y-1)c|=1u<<(__builtin_ctz(x)^__builtin_ctz(y));return c;}
U localMask(U a){U c=xorMask(a,F)|1;for(unsigned x=a;x;x&=x-1)for(unsigned y=x&(x-1);y;y&=y-1)c|=1u<<(__builtin_ctz(x)^__builtin_ctz(y));return c;}
inline bool merge(State &st,int i,U mask,int count){
 st.cover[i]|=mask;st.used[i]+=count;
 return int(st.used[i])-pop(st.cover[i])<=cap[i]-16;
}
bool put(const State &st,State &next,int i,int k){
 next=st;int m=mult[i];if(!merge(next,G[i],opt[i][k].local,5*m+m*(m-1)/2+1))return false;
 for(int j=0;j<n;j++)if(asg[j]>=0){
  U q=cross[i][j][k][asg[j]];
  int cnt=m*mult[j];
  for(int z:tri[i][j])if(!merge(next,z,q,cnt))return false;
 }
 return true;
}
void dfs(State &st,int depth,vector<uint32_t> dom){
 if(++nodes>capnodes){capped=true;return;}
 if(depth==n){
  leaves++;
  for(int p=0;p<21;p++)if(st.cover[p]!=65535)return;
  found=true;cout<<"SOLUTION";for(int i=0;i<n;i++){cout<<" "<<G[i]<<":"<<opt[i][asg[i]].mask;}cout<<endl;return;
 }
 int best=-1,num=100;
 // Forward checking on current state; MRV, preferring larger groups.
 for(int i=0;i<n;i++)if(asg[i]<0){
  uint32_t a=dom[i],d=0;State tmp;
  for(;a;a&=a-1){int k=__builtin_ctz(a);if(put(st,tmp,i,k))d|=1u<<k;}
  dom[i]=d;int c=__builtin_popcount(d);if(!c){prunes++;return;}
  if(c<num||(c==num&&mult[i]>mult[best]))best=i,num=c;
 }
 for(uint32_t a=dom[best];a&&!found&&!capped;a&=a-1){
  int k=__builtin_ctz(a);State tmp;bool ok=put(st,tmp,best,k);assert(ok);asg[best]=k;dfs(tmp,depth+1,dom);asg[best]=-1;
 }
}
int main(int argc,char**argv){
 if(argc>1)capnodes=stoull(argv[1]);
 auto rot=[](int x){int y=0;for(int i=0;i<3;i++){int k=x>>(2*i)&3;y|=(k==0?0:k==1?2:k==2?3:1)<<(2*i);}return y;};
 int id[64]={},sz=0;for(int i=1;i<64;i++){int j=rot(i),k=rot(j);if(i==min({i,j,k})){id[i]=id[j]=id[k]=sz;P[sz++]=i;}}
 for(int c=0;c<2;c++){
  for(int &x:s)if(!(cin>>x))return 0;
  n=0;fill(cap,cap+21,0);
  vector<int> doubles;int triple=-1;
  for(int i=0;i<21;i++)if(s[i]){G[n]=i;mult[n]=s[i];cap[i]=5*s[i]+s[i]*(s[i]-1)/2+1;if(s[i]==2)doubles.push_back(n);if(s[i]==3)triple=n;n++;}
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int q=P[G[j]];for(int k=0;k<3;k++){int z=id[P[G[i]]^q];tri[i][j][k]=tri[j][i][k]=z;cap[z]+=mult[i]*mult[j];q=rot(q);}}
  vector<vector<int>> patterns;
  if(c==0){vector<int> d={13,14,15};do{vector<int> v(n);for(int i=0;i<3;i++)v[doubles[i]]=d[i];patterns.push_back(v);}while(next_permutation(d.begin(),d.end()));}
  else{for(int e=0;e<6;e++)for(int v=1;v<16;v++){vector<int> pat(n);int k=0;int ds[]={7,11,13,14,15};for(int i=0;i<6;i++)pat[doubles[i]]=i==e?v:ds[k++];patterns.push_back(pat);}}
  int pid=0,closed=0,caps=0;
  for(auto pat:patterns){
   // All allowed translations of each prescribed label shape.
   for(int i=0;i<n;i++){
    opt[i].clear();set<U> seen;
    U base=mult[i]==1?1:mult[i]==2?U(1|(1u<<pat[i])):U(1|(1u<<7)|(1u<<11));
    for(int x=0;x<16;x++){U mask=xorMask(base,1u<<x);if(seen.insert(mask).second)opt[i].push_back({mask,localMask(mask)});}
   }
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
    cross[i][j].assign(opt[i].size(),vector<U>(opt[j].size()));
    for(int k=0;k<(int)opt[i].size();k++)for(int t=0;t<(int)opt[j].size();t++)cross[i][j][k][t]=xorMask(opt[i][k].mask,opt[j][t].mask);
   }
   fill(asg,asg+21,-1);State st;nodes=leaves=prunes=0;capped=found=false;vector<uint32_t> dom;
   for(int i=0;i<n;i++)dom.push_back((1u<<opt[i].size())-1);
   dfs(st,0,dom);
   cout<<"case "<<c<<" pattern "<<pid++<<" nodes "<<nodes<<" prunes "<<prunes<<" leaves "<<leaves<<" "<<(found?"YES":capped?"CAP":"NO")<<endl;
   closed+=!capped&&!found;caps+=capped;
   if(found)return 0;
  }
  cout<<"SUMMARY "<<c<<" closed "<<closed<<" caps "<<caps<<endl;
 }
}
