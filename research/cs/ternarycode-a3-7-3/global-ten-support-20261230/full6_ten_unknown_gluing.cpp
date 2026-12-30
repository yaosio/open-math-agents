// Exact capacity screen of 10-high support mask3728264 (five edges).
// Exported domains cover all oriented exceptional six-tail pairs with root
// isometry and first variable stabilizer quotient. No singleton highs.
// Relaxation PASS is not a code; zero completed passes excludes support.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using V=uint32_t;const U F=(U(1)<<81)-1;
int P[27][3],Q[81][4],D[27][27],T[81][81],which[27],E[5][2];U A2[81],A3[81];V farP[27];int ncomp;
int pc(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
U parse(string s){U x=0;for(char c:s)x=x*10+(c-'0');return x;}
string dec(U x){if(!x)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
struct K{U x;int cap;bool operator==(const K&y)const{return x==y.x&&cap==y.cap;}};
struct Hash{size_t operator()(K k)const{return hash<uint64_t>{}(uint64_t(k.x))^(hash<uint64_t>{}(uint64_t(k.x>>64))*0x9e3779b97f4a7c15ULL)^(size_t(k.cap)*0xc2b2ae35);}};
unordered_map<K,int,Hash> cache;
bool clique(U m,int k){if(!k)return true;while(pc(m)>=k){U b=m&-m;m-=b;int j=first(b);if(clique(m&A3[j],k-1))return true;}return false;}
int cap(U m,int lim){lim=min(lim,pc(m));if(lim<=1)return lim;K key{m,lim};auto i=cache.find(key);if(i!=cache.end())return i->second;int n=lim;while(n&&!clique(m,n))n--;if(cache.size()<2000000)cache.emplace(key,n);return n;}
U adj(U m,U*A){U p=F;for(;m;m&=m-1)p&=A[first(m)];return p;}
struct Pair{U x[2],a[2];};vector<Pair>dom[5];vector<vector<unsigned char>>compat[5][5];
uint64_t nodes=0,pruneRaw=0,pruneExact=0,pruneReverse=0;bool timeout=false,pass=false;int chosen[5]={};chrono::steady_clock::time_point start;double limit=180;
int tailcap(V m){if(!m)return 0;int ans=1;for(V p=m;p;p&=p-1){int i=__builtin_ctz(p);V q=m&farP[i];if(q)ans=2;for(V z=q;z;z&=z-1)if(q&farP[__builtin_ctz(z)])return 3;}return ans;}
int marginal(const array<U,27>&ps,const int*caps,int mask,bool pairBound){
 int base[9]={};for(int i=0;i<ncomp;i++)if(mask>>i&1)for(int j=0;j<2;j++)for(int a=0;a<3;a++)base[3*a+P[E[i][j]][a]]+=6;
 int total[3]={};
 for(int i=0;i<3;i++)for(int a=0;a<3;a++){
  U pool=0;int s=0,group[9],n=0;
  for(int p=0;p<27;p++)if(caps[p]&&P[p][i]==a){pool|=ps[p];s+=caps[p];group[n++]=p;}
  int u=min(s,pc(pool));if(pairBound)for(int j=0;j<n;j++)for(int k=0;k<j;k++){int p=group[j],q=group[k];u=min(u,s-caps[p]-caps[q]+pc(ps[p]|ps[q]));}
  u=min(38,base[3*i+a]+u);if(u<26)return -1;total[i]+=u;
 }
 return min({total[0],total[1],total[2]});
}
bool bound(const array<U,27>&ps,int mask){
 int raw[27]={},c[27]={},base=12*__builtin_popcount((unsigned)mask),sum=base;
 for(int p=0;p<27;p++)if(which[p]<0||!(mask>>which[p]&1)){raw[p]=min(which[p]<0?5:6,pc(ps[p]));if(which[p]>=0&&raw[p]<6)return false;sum+=raw[p];}
 if(sum<100||marginal(ps,raw,mask,false)<100){pruneRaw++;return false;}
 sum=base;for(int p=0;p<27;p++)if(raw[p]){c[p]=cap(ps[p],raw[p]);if(which[p]>=0&&c[p]<6)return false;sum+=c[p];}
 if(sum<100||marginal(ps,c,mask,true)<100){pruneExact++;return false;}
 V pools[81]={};for(int p=0;p<27;p++)if(c[p])for(U x=ps[p];x;x&=x-1)pools[first(x)]|=V(1)<<p;
 int t=base;for(int i=0;i<81;i++)t+=tailcap(pools[i]);if(t<100){pruneReverse++;return false;}return true;
}
array<U,27> apply(const array<U,27>&ps,int i,int a){auto next=ps;for(int j=0;j<2;j++)for(int p=0;p<27;p++){int d=D[E[i][j]][p];if(d==1)next[p]&=dom[i][a].a[j];else if(d==2)next[p]&=~dom[i][a].x[j];}return next;}
void dfs(const array<U,27>&ps,int mask,const array<vector<int>,5>&cands){
 nodes++;if(nodes%65536==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>limit){timeout=true;return;}
 if(!bound(ps,mask))return;
 if(mask==(1<<ncomp)-1){pass=true;cout<<"PASS_RELAXATION";for(int i=0;i<ncomp;i++)cout<<" "<<chosen[i]<<":"<<dec(dom[i][chosen[i]].x[0])<<","<<dec(dom[i][chosen[i]].x[1]);cout<<endl;return;}
 int j=-1;for(int i=0;i<ncomp;i++)if(!(mask>>i&1)&&(j<0||cands[i].size()<cands[j].size()))j=i;
 for(int a:cands[j]){
  array<vector<int>,5>next;bool good=true;
  for(int i=0;i<ncomp;i++)if(i!=j&&!(mask>>i&1)){auto&L=next[i];auto&R=compat[j][i][a];for(int b:cands[i])if(R[b])L.push_back(b);if(L.empty()){good=false;break;}}
  if(!good)continue;
  chosen[j]=a;dfs(apply(ps,j,a),mask|1<<j,next);if(pass||timeout)return;
 }
}
int main(int argc,char**argv){
 if(argc>1)limit=atof(argv[1]);
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}
 for(int i=0;i<81;i++){int x=i;for(int j=3;j>=0;j--)Q[i][j]=x%3,x/=3;}
 for(int i=0;i<27;i++)for(int j=0;j<27;j++){for(int k=0;k<3;k++)D[i][j]+=P[i][k]!=P[j][k];if(D[i][j]==3)farP[i]|=V(1)<<j;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){for(int k=0;k<4;k++)T[i][j]+=Q[i][k]!=Q[j][k];if(T[i][j]>=2)A2[i]|=U(1)<<j;if(T[i][j]>=3)A3[i]|=U(1)<<j;}
 fill(which,which+27,-1);cin>>ncomp;assert(ncomp==5);
 for(int i=0;i<ncomp;i++){int n;cin>>E[i][0]>>E[i][1]>>n;assert(D[E[i][0]][E[i][1]]==1);which[E[i][0]]=which[E[i][1]]=i;for(int j=0;j<n;j++){string a,b;cin>>a>>b;U x=parse(a),y=parse(b);assert(pc(x)==6&&pc(y)==6&&clique(x,6)&&clique(y,6));assert((adj(x,A2)&y)==y);dom[i].push_back({{x,y},{adj(x,A2),adj(y,A2)}});}}
 for(int i=0;i<ncomp;i++)for(int j=0;j<ncomp;j++)if(i!=j){compat[i][j].resize(dom[i].size());for(int a=0;a<(int)dom[i].size();a++){auto&L=compat[i][j][a];L.resize(dom[j].size());for(int b=0;b<(int)dom[j].size();b++){bool ok=true;for(int p=0;p<2;p++)for(int q=0;q<2;q++){int d=D[E[i][p]][E[j][q]];assert(d>=2);if(d==2&&(dom[i][a].x[p]&dom[j][b].x[q]))ok=false;}L[b]=ok;}}}
 assert(dom[0].size()==1);array<U,27>ps0;ps0.fill(F);auto ps=apply(ps0,0,0);array<vector<int>,5>cand;
 for(int i=1;i<ncomp;i++)for(int j=0;j<(int)dom[i].size();j++)if(compat[0][i][0][j])cand[i].push_back(j);
 cout<<"domains";for(int i=0;i<ncomp;i++)cout<<" "<<dom[i].size();cout<<endl;
 start=chrono::steady_clock::now();dfs(ps,1,cand);
 cout<<"RESULT pass "<<pass<<" timeout "<<timeout<<" nodes "<<nodes<<" raw prunes "<<pruneRaw<<" exact "<<pruneExact<<" reverse "<<pruneReverse<<" cache "<<cache.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
