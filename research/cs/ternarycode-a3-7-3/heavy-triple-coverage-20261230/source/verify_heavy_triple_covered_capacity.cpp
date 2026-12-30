// Independent heavy-only bound: enumerate all 4D heptads (2592),
// normalize first heavy and subsequent roots by actual tail isometries,
// then perform direct exact covered-cell assignments.
#include<bits/stdc++.h>
using namespace std;using M=__uint128_t;const M F=(M(1)<<81)-1;
int V[81][4],P[27][3],DP[27][27];M A[81],B[81];
int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(M x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
M adj(M x){M p=F;for(;x;x&=x-1)p&=B[first(x)];return p;}
template<class Fn>void en(M p,int k,M m,Fn&&fn){if(!k){fn(m);return;}while(pc(p)>=k){int j=first(p);M b=M(1)<<j;p^=b;en(p&A[j],k-1,m|b,fn);}}
M transform(M s,const array<int,81>&m){M z=0;for(;s;s&=s-1)z|=M(1)<<m[first(s)];return z;}
bool paircap(M s){for(;s;s&=s-1){int i=first(s);if((s^(M(1)<<i))&A[i])return true;}return false;}
int onecap(M s){return paircap(s)?2:s?1:0;}
int twin(M s){
 int n=pc(s);if(n<=2)return n;
 bool edge=false;
 for(M a=s;a;a&=a-1){int i=first(a);for(M b=(a^(M(1)<<i))&A[i];b;b&=b-1){
  int j=first(b);edge=true;
  if(paircap(s&~((M(1)<<i)|(M(1)<<j))))return 4;
 }}
 return edge?3:2;
}
vector<int> O;int H[3]={0,4,8};long long dfsnodes=0;
bool coverdfs(vector<M> pool,int mask,int target,const vector<int>& Q){
 dfsnodes++;
 if(target==0)return true;
 int n=Q.size(),cap=0;int caps[12]={};
 for(int i=0;i<n;i++)if(mask>>i&1)cap+=(caps[i]=onecap(pool[i]));
 if(cap<target)return false;
 int at=-1,best=INT_MAX,lo=0,hi=0;
 for(int i=0;i<n;i++)if(mask>>i&1){
  int a=max(0,target-(cap-caps[i])),b=min(caps[i],target),num=0;
  for(int k=a;k<=b;k++)en(pool[i],k,0,[&](M){num++;});
  if(num<best)best=num,at=i,lo=a,hi=b;
 }
 assert(at>=0);
 bool found=false;
 for(int k=hi;k>=lo&&!found;k--)en(pool[at],k,0,[&](M s){
  if(found)return;
  vector<M> next=pool;M q=adj(s);
  for(int j=0;j<n;j++)if(j!=at&&(mask>>j&1)){
   int d=DP[Q[at]][Q[j]];
   if(d==1)next[j]&=q;else if(d==2)next[j]&=~s;
  }
  if(coverdfs(move(next),mask^(1<<at),target-k,Q))found=true;
 });
 return found;
}
int main(){
 for(int i=0;i<81;i++){int x=i;for(int j=3;j>=0;j--)V[i][j]=x%3,x/=3;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){int d=0;for(int k=0;k<4;k++)d+=V[i][k]!=V[j][k];if(d>=2)B[i]|=M(1)<<j;if(d>=3)A[i]|=M(1)<<j;}
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}
 for(int i=0;i<27;i++)for(int j=0;j<27;j++)for(int k=0;k<3;k++)DP[i][j]+=P[i][k]!=P[j][k];
 vector<M> all;en(F,7,0,[&](M s){all.push_back(s);});assert(all.size()==2592);
 M h0=0;for(int i:{4,11,24,35,39,46,54})h0|=M(1)<<i;
 assert(find(all.begin(),all.end(),h0)!=all.end());
 array<int,4> pi{0,1,2,3};vector<array<int,81>> stab;set<M> orb;
 do{for(int t=0;t<81;t++)for(int s=0;s<16;s++){
  array<int,81> m;
  for(int x=0;x<81;x++){int p=0;for(int j=0;j<4;j++)p=3*p+(V[x][pi[j]]*(1+(s>>j&1))+V[t][j])%3;m[x]=p;}
  M z=transform(h0,m);orb.insert(z);if(z==h0)stab.push_back(m);
 }}while(next_permutation(pi.begin(),pi.end()));
 assert(orb==set<M>(all.begin(),all.end())&&stab.size()==12);
 vector<int> Q;for(int i=0;i<27;i++){if(find(H,H+3,i)!=H+3)continue;bool cov=false;for(int h:H)cov|=DP[i][h]==1;if(cov){O.push_back(i);if(P[i][0]==0)Q.push_back(i);}}
 assert(O.size()==12&&Q.size()==6);
 long long total=0,h1cnt=0,pair[13]={},ring[13]={},allcov[25]={};
 ofstream report("../scratch-cache/heavy-triple-covered-capacity-survivors.txt");
 for(M h1:all){if(h1&h0)continue;bool canon=true;for(auto&m:stab)if(transform(h1,m)<h1){canon=false;break;}if(!canon)continue;h1cnt++;
  vector<array<int,81>> st;for(auto&m:stab)if(transform(h1,m)==h1)st.push_back(m);
  for(M h2:all){if(h2&(h0|h1))continue;bool c=true;for(auto&m:st)if(transform(h2,m)<h2){c=false;break;}if(!c)continue;total++;
   M HS[3]={h0,h1,h2};M J[3]={adj(h0),adj(h1),adj(h2)};
   M XP[3]={J[0]&J[1]&~h2,J[0]&J[2]&~h1,J[1]&J[2]&~h0};
   int upper=twin(XP[0])+twin(XP[1])+twin(XP[2]);
   for(int k=9;k<=upper;k++)pair[k]++;
   if(upper<9)continue;
   vector<M> pools;
   for(int p:Q){M m=F;for(int j=0;j<3;j++){if(DP[p][H[j]]==1)m&=J[j];else if(DP[p][H[j]]==2)m&=~HS[j];}pools.push_back(m);}
   int maxr=0;for(int k=min(upper,12);k>=9;k--)if(coverdfs(pools,63,k,Q)){maxr=k;break;}
   if(!maxr)continue;
   for(int k=9;k<=maxr;k++)ring[k]++;
   vector<M> op;
   for(int p:O){M m=F;for(int j=0;j<3;j++){if(DP[p][H[j]]==1)m&=J[j];else if(DP[p][H[j]]==2)m&=~HS[j];}op.push_back(m);}
   int maxo=0;for(int k=min(maxr+12,24);k>=21;k--)if(coverdfs(op,4095,k,O)){maxo=k;break;}
   if(maxo){for(int k=21;k<=maxo;k++)allcov[k]++;report<<"case "<<maxr<<" "<<maxo;for(M h:HS){report<<":";for(;h;h&=h-1)report<<" "<<first(h);}report<<"\n";}
  }
 }
 cout<<"heptads "<<all.size()<<" stabilizer "<<stab.size()<<" h1 reps "<<h1cnt<<" normalized triples "<<total<<" dfs nodes "<<dfsnodes<<"\n";
 for(int k=9;k<=12;k++)cout<<"offdiag target "<<k<<" paircap "<<pair[k]<<" exact "<<ring[k]<<"\n";
 for(int k=21;k<=24;k++)cout<<"all covered target "<<k<<" exact "<<allcov[k]<<"\n";
}
