// Exact last 11-high support root assignment. Independent C++ residual
// capacity search with no singleton symmetry assumptions. Fixed 8 six-fibers;
// choose a six-subset in each of three isolated high cells. Exact cap of
// extensions, deliberately ignoring future blockers from extra words.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using V=uint32_t;const U F=(U(1)<<81)-1;
int P[27][3],Q[81][4],D[27][27],T[81][81],sing[3],pos[27],qcap[27];U A2[81],A3[81],fixedMasks[27];V farP[27];
int pc(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
U parse(string s){U x=0;for(char c:s)x=x*10+(c-'0');return x;}
string dec(U x){if(!x)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
struct K{U x;int cap;bool operator==(const K&y)const{return x==y.x&&cap==y.cap;}};
struct Hash{size_t operator()(K k)const{return hash<uint64_t>{}(uint64_t(k.x))^(hash<uint64_t>{}(uint64_t(k.x>>64))*0x9e3779b97f4a7c15ULL)^(size_t(k.cap)*0xc2b2ae35);}};
unordered_map<K,int,Hash> cache;bool clique(U m,int k){if(!k)return true;while(pc(m)>=k){U b=m&-m;m-=b;int j=first(b);if(clique(m&A3[j],k-1))return true;}return false;}
int cap(U m,int lim){lim=min(lim,pc(m));if(lim<=1)return lim;K key{m,lim};auto i=cache.find(key);if(i!=cache.end())return i->second;int n=lim;while(n&&!clique(m,n))n--;if(cache.size()<1000000)cache.emplace(key,n);return n;}
U adj(U m,U* A){U p=F;for(;m;m&=m-1)p&=A[first(m)];return p;}
struct Set{U m,a2,a3;};vector<Set> S;vector<int> dom[3];
int fixedPlane[9]={},saved[3]={},chosen[3]={-1,-1,-1};uint64_t nodes[4]={},passes=0,pruneRaw=0,pruneExact=0,pruneReverse=0;double limit=240;chrono::steady_clock::time_point start;bool timeout=false;
int tailcap(V m){if(!m)return 0;int ans=1;for(V p=m;p;p&=p-1){int i=__builtin_ctz(p);V q=m&farP[i];if(q)ans=2;for(V z=q;z;z&=z-1)if(q&farP[__builtin_ctz(z)])return 3;}return ans;}
int marginal(const array<U,27>&ps,const int* caps,int mask,bool pairBound){
 int base[9];copy(fixedPlane,fixedPlane+9,base);
 for(int i=0;i<3;i++)if(mask>>i&1)for(int a=0;a<3;a++)base[3*a+P[sing[i]][a]]+=saved[i];
 int total[3]={};
 for(int i=0;i<3;i++)for(int a=0;a<3;a++){
  U pool=0;int s=0,group[9],n=0;
  for(int p=0;p<27;p++)if(caps[p]&&P[p][i]==a){pool|=ps[p];s+=caps[p];group[n++]=p;}
  int u=min(s,pc(pool));
  if(pairBound)for(int j=0;j<n;j++)for(int k=0;k<j;k++){int p=group[j],q=group[k];u=min(u,s-caps[p]-caps[q]+pc(ps[p]|ps[q]));}
  u=min(38,base[3*i+a]+u);if(u<26)return -1;total[i]+=u;
 }
 return min({total[0],total[1],total[2]});
}
bool bound(const array<U,27>&ps,int mask){
 int raw[27]={},c[27]={};int sum=48;
 for(int i=0;i<3;i++)if(mask>>i&1)sum+=saved[i];
 int savedbase=sum;
 for(int p=0;p<27;p++)if(!fixedMasks[p]&&(pos[p]<0||!(mask>>pos[p]&1))){
  raw[p]=min(qcap[p],pc(ps[p]));if(pos[p]>=0&&raw[p]<6)return false;sum+=raw[p];
 }
 if(sum<100||marginal(ps,raw,mask,false)<100){pruneRaw++;return false;}
 sum=savedbase;for(int p=0;p<27;p++)if(raw[p]){c[p]=cap(ps[p],raw[p]);if(pos[p]>=0&&c[p]<6)return false;sum+=c[p];}
 if(sum<100||marginal(ps,c,mask,true)<100){pruneExact++;return false;}
 V pools[81]={};for(int p=0;p<27;p++)if(c[p])for(U x=ps[p];x;x&=x-1)pools[first(x)]|=V(1)<<p;
 int t=savedbase;for(int i=0;i<81;i++)t+=tailcap(pools[i]);if(t<100){pruneReverse++;return false;}
 return true;
}
void dfs(const array<U,27>& ps,int mask){
 int depth=__builtin_popcount((unsigned)mask);nodes[depth]++;
 if((nodes[0]+nodes[1]+nodes[2]+nodes[3])%65536==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>limit){timeout=true;return;}
 if(!bound(ps,mask))return;
 if(depth==3){
  passes++;cout<<"PASS "<<passes<<" masks "<<dec(S[chosen[0]].m)<<" "<<dec(S[chosen[1]].m)<<" "<<dec(S[chosen[2]].m)<<endl;
  if(passes>=1000)timeout=true;return;
 }
 vector<int> best;int ci=-1;
 for(int i=0;i<3;i++)if(!(mask>>i&1)){
  vector<int> cand;U pm=ps[sing[i]];
  for(int j:dom[i])if((S[j].m&pm)==S[j].m)cand.push_back(j);
  if(ci<0||cand.size()<best.size())ci=i,best.swap(cand);
 }
 if(ci<0||best.empty())return;
 int p=sing[ci];
 for(int j:best){
  auto&x=S[j];saved[ci]=6+cap(ps[p]&x.a3,2);chosen[ci]=j;auto next=ps;
  for(int q=0;q<27;q++)if(D[p][q]==1)next[q]&=x.a2;else if(D[p][q]==2)next[q]&=~x.m;
  dfs(next,mask|(1<<ci));if(timeout)return;
 }
}
int main(int argc,char**argv){
 if(argc>1)limit=atof(argv[1]);
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}
 for(int i=0;i<81;i++){int x=i;for(int j=3;j>=0;j--)Q[i][j]=x%3,x/=3;}
 for(int i=0;i<27;i++)for(int j=0;j<27;j++){for(int k=0;k<3;k++)D[i][j]+=P[i][k]!=P[j][k];if(D[i][j]==3)farP[i]|=V(1)<<j;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){for(int k=0;k<4;k++)T[i][j]+=Q[i][k]!=Q[j][k];if(T[i][j]>=2)A2[i]|=U(1)<<j;if(T[i][j]>=3)A3[i]|=U(1)<<j;}
 int a,b,n;cin>>a>>b>>n;assert(a==8&&b==3&&n==12528);
 for(int i=0;i<a;i++){int p;string s;cin>>p>>s;fixedMasks[p]=parse(s);assert(pc(fixedMasks[p])==6);for(int j=0;j<3;j++)fixedPlane[3*j+P[p][j]]+=6;}
 fill(pos,pos+27,-1);fill(qcap,qcap+27,5);for(int i=0;i<3;i++){cin>>sing[i];pos[sing[i]]=i;qcap[sing[i]]=8;}
 // Verify every fixed high pair and imported tail six-clique.
 for(int p=0;p<27;p++)if(fixedMasks[p])for(int q=0;q<27;q++)if(fixedMasks[q])for(U x=fixedMasks[p];x;x&=x-1)for(U y=fixedMasks[q];y;y&=y-1)if(p!=q||first(x)!=first(y))assert(D[p][q]+T[first(x)][first(y)]>=3);
 array<U,27>ps;ps.fill(F);
 for(int p=0;p<27;p++)if(fixedMasks[p]){
  U b=adj(fixedMasks[p],A2);
  for(int q=0;q<27;q++)if(D[p][q]==1)ps[q]&=b;else if(D[p][q]==2)ps[q]&=~fixedMasks[p];
 }
 set<U>unique;
 for(int i=0;i<n;i++){string s;cin>>s;U m=parse(s);assert(pc(m)==6&&clique(m,6)&&unique.insert(m).second);S.push_back({m,adj(m,A2),adj(m,A3)});for(int j=0;j<3;j++)if((m&ps[sing[j]])==m)dom[j].push_back(i);}
 cout<<"initial singleton domains";for(auto&d:dom)cout<<" "<<d.size();cout<<endl;
 start=chrono::steady_clock::now();dfs(ps,0);
 cout<<"RESULT passes "<<passes<<" timeout "<<timeout<<" nodes";for(auto z:nodes)cout<<" "<<z;cout<<" raw prunes "<<pruneRaw<<" exact "<<pruneExact<<" reverse "<<pruneReverse<<" cache "<<cache.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
