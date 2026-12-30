// Complete exact component and singleton-six-subset screen for 10 high
// support geometries with one isolated high cell. If capacity passes,
// attempt exact residual clique <=128 candidates; larger case unresolved.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using V=uint32_t;const U F=(U(1)<<81)-1;
int GM[12][81],ng;int P[27][3],Q[81][4],D[27][27],T[81][81],which[27],singleP[5],spos[27],ns,ncomp;vector<int>E[6];U A2[81],A3[81];V farP[27];
int pc(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(U x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
U parse(string s){U x=0;for(char c:s)x=x*10+(c-'0');return x;}
string dec(U x){if(!x)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
struct K{U x;int cap;bool operator==(const K&y)const{return x==y.x&&cap==y.cap;}};
struct Hash{size_t operator()(K k)const{return hash<uint64_t>{}(uint64_t(k.x))^(hash<uint64_t>{}(uint64_t(k.x>>64))*0x9e3779b97f4a7c15ULL)^(size_t(k.cap)*0xc2b2ae35);}};
unordered_map<K,int,Hash> cache;bool clique(U m,int k){if(!k)return true;while(pc(m)>=k){U b=m&-m;m-=b;int j=first(b);if(clique(m&A3[j],k-1))return true;}return false;}
int cap(U m,int lim){lim=min(lim,pc(m));if(lim<=1)return lim;K key{m,lim};auto i=cache.find(key);if(i!=cache.end())return i->second;int n=lim;while(n&&!clique(m,n))n--;if(cache.size()<1500000)cache.emplace(key,n);return n;}
U adj(U m,U*A){U p=F;for(;m;m&=m-1)p&=A[first(m)];return p;}
struct Placement{U x[3],a[3];};
struct Six{U x,a,b;};vector<Six>catalog;vector<Placement>dom[6];vector<vector<unsigned char>>compat[6][6];
uint64_t nodes=0,snodes=0,packnodes=0,passes=0,pruneRaw=0,pruneExact=0,pruneReverse=0;bool timeout=false,actual=false,unresolved=false;int chosen[6]={};U chosenSingles[5];int savedSingles[5];chrono::steady_clock::time_point start;double limit=45;
bool timeup(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>limit;}
int tailcap(V m){if(!m)return 0;int ans=1;for(V p=m;p;p&=p-1){int i=__builtin_ctz(p);V q=m&farP[i];if(q)ans=2;for(V z=q;z;z&=z-1)if(q&farP[__builtin_ctz(z)])return 3;}return ans;}
int marginal(const array<U,27>&ps,const int*caps,int mask,int smask,bool pairBound,bool hall=false){
 int base[9]={};for(int i=0;i<ncomp;i++)if(mask>>i&1)for(int p:E[i])for(int a=0;a<3;a++)base[3*a+P[p][a]]+=6;
 for(int j=0;j<ns;j++)if(smask>>j&1)for(int a=0;a<3;a++)base[3*a+P[singleP[j]][a]]+=savedSingles[j];
 int total[3]={};
 for(int i=0;i<3;i++)for(int a=0;a<3;a++){
  U pool=0;int s=0,group[9],n=0;
  for(int p=0;p<27;p++)if(caps[p]&&P[p][i]==a){pool|=ps[p];s+=caps[p];group[n++]=p;}
  int u=min(s,pc(pool));if(pairBound)for(int j=0;j<n;j++)for(int k=0;k<j;k++){int p=group[j],q=group[k];u=min(u,s-caps[p]-caps[q]+pc(ps[p]|ps[q]));}
  if(hall&&n>1){
   U unions[1<<9]={};int sums[1<<9]={},hc[1<<9]={};
   for(int m=1;m<(1<<n);m++){int b=__builtin_ctz((unsigned)m),r=m&(m-1),p=group[b];unions[m]=unions[r]|ps[p];sums[m]=sums[r]+caps[p];hc[m]=hc[r]+(which[p]>=0||spos[p]>=0);int z=pc(unions[m]);if(z<6*hc[m])return -1;u=min(u,s-sums[m]+z);}
  }
  u=min(38,base[3*i+a]+u);if(u<26)return -1;total[i]+=u;
 }
 return min({total[0],total[1],total[2]});
}
bool bound(const array<U,27>&ps,int mask,int smask){
 int raw[27]={},c[27]={},base=0;for(int j=0;j<ns;j++)if(smask>>j&1)base+=savedSingles[j];
 for(int i=0;i<ncomp;i++)if(mask>>i&1)base+=6*E[i].size();
 int sum=base;
 for(int p=0;p<27;p++)if((which[p]<0||!(mask>>which[p]&1))&&!(spos[p]>=0&&(smask>>spos[p]&1))){
  raw[p]=min(spos[p]>=0?8:which[p]<0?5:6,pc(ps[p]));
  if((which[p]>=0||spos[p]>=0)&&raw[p]<6)return false;sum+=raw[p];
 }
 if(sum<100||marginal(ps,raw,mask,smask,false)<100){pruneRaw++;return false;}
 sum=base;for(int p=0;p<27;p++)if(raw[p]){c[p]=cap(ps[p],raw[p]);if((which[p]>=0||spos[p]>=0)&&c[p]<6)return false;sum+=c[p];}
 if(sum<100||marginal(ps,c,mask,smask,true)<100){pruneExact++;return false;}
 V pools[81]={};for(int p=0;p<27;p++)if(c[p])for(U x=ps[p];x;x&=x-1)pools[first(x)]|=V(1)<<p;
 int t=base;for(int i=0;i<81;i++)t+=tailcap(pools[i]);if(t<100){pruneReverse++;return false;}
 if(smask&&(smask!=(1<<ns)-1)&&marginal(ps,c,mask,smask,true,true)<100)return false;
 return true;
}
array<U,27> apply(const array<U,27>&ps,int i,int a){auto next=ps;for(int j=0;j<(int)E[i].size();j++)for(int p=0;p<27;p++){int d=D[E[i][j]][p];if(d==1)next[p]&=dom[i][a].a[j%3];else if(d==2)next[p]&=~dom[i][a].x[j%3];}return next;}
bool extra(const array<U,27>&ps){
 vector<pair<int,int>> W;for(int p=0;p<27;p++)if(which[p]<0){U pool=spos[p]>=0?ps[p]&adj(chosenSingles[spos[p]],A3):ps[p];for(U z=pool;z;z&=z-1)W.emplace_back(p,first(z));}
 int n=W.size();if(n<40)return false;if(n>128){unresolved=true;return false;}
 U all=n==128?~U(0):(U(1)<<n)-1;
 vector<U> G(27),adj(n);int cnt[27]={},lim[27];fill(lim,lim+27,5);for(int j=0;j<ns;j++)lim[singleP[j]]=2;
 for(int i=0;i<n;i++){auto [p,x]=W[i];G[p]|=U(1)<<i;for(int j=0;j<n;j++)if(i!=j&&D[p][W[j].first]+T[x][W[j].second]>=3)adj[i]|=U(1)<<j;}
 vector<int>S;
 function<bool(U)> dfs=[&](U P){
  packnodes++;if(packnodes%1024==0&&timeup()){timeout=true;return false;}
  int need=40-S.size();if(need<=0)return true;if(pc(P)<need)return false;
  int ub=0;for(int i=0;i<27;i++)ub+=min(pc(P&G[i]),lim[i]-cnt[i]);if(ub<need)return false;
  vector<int>ord,colors;U Z=P;int c=0;
  while(Z){c++;U q=Z;while(q){U b=q&-q;int v=first(b);Z-=b;q&=Z&~adj[v];ord.push_back(v);colors.push_back(c);}}
  for(int j=int(ord.size())-1;j>=0;j--){if(colors[j]<need)return false;int v=ord[j],p=W[v].first;U b=U(1)<<v;if(!(P&b))continue;cnt[p]++;S.push_back(v);U next=P&adj[v];if(cnt[p]==lim[p])next&=~G[p];if(dfs(next))return true;S.pop_back();cnt[p]--;if(timeout)return false;P&=~b;}
  return false;
 };
 if(!dfs(all))return false;
 vector<pair<int,int>> code;
 for(int i=0;i<ncomp;i++)for(int j=0;j<(int)E[i].size();j++)for(U m=dom[i][chosen[i]].x[j%3];m;m&=m-1)code.emplace_back(E[i][j],first(m));
 for(int j=0;j<ns;j++)for(U m=chosenSingles[j];m;m&=m-1)code.emplace_back(singleP[j],first(m));for(int x:S)code.push_back(W[x]);
 assert(code.size()==100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(D[code[i].first][code[j].first]+T[code[i].second][code[j].second]>=3);
 cout<<"VERIFIED100";for(auto [p,q]:code)cout<<" "<<81*p+q;cout<<endl;actual=true;return true;
}
U image(U m,int g){U z=0;for(;m;m&=m-1)z|=U(1)<<GM[g][first(m)];return z;}
void singleDFS(const array<U,27>&ps,int mask,int smask,const vector<vector<int>>&sd,int stab){
 snodes++;if(snodes%4096==0&&timeup()){timeout=true;return;}if(!bound(ps,mask,smask))return;
 if(smask==(1<<ns)-1){passes++;extra(ps);return;}
 int ci=-1;vector<int>C;
 for(int j=0;j<ns;j++)if(!(smask>>j&1)){vector<int>x;U pool=ps[singleP[j]];for(int k:sd[j])if((catalog[k].x&pool)==catalog[k].x)x.push_back(k);if(ci<0||x.size()<C.size())ci=j,C.swap(x);}
 if(ci<0||C.empty())return;int p=singleP[ci];
 for(int j:C){auto&s=catalog[j];int nextstab=stab;bool canonical=true;
  if(__builtin_popcount((unsigned)stab)>1)for(int g=0;g<ng;g++)if(stab>>g&1){U v=image(s.x,g);if(v<s.x){canonical=false;break;}if(v!=s.x)nextstab&=~(1<<g);}
  if(!canonical)continue;
  savedSingles[ci]=6+cap(ps[p]&s.b,2);chosenSingles[ci]=s.x;auto next=ps;
  for(int q=0;q<27;q++)if(D[p][q]==1)next[q]&=s.a;else if(D[p][q]==2)next[q]&=~s.x;
  singleDFS(next,mask,smask|1<<ci,sd,nextstab);if(actual||timeout||unresolved)return;
 }
}
void dfs(const array<U,27>&ps,int mask,const array<vector<int>,6>&cands){
 nodes++;if(nodes%16384==0&&timeup()){timeout=true;return;}if(!bound(ps,mask,0))return;
 if(mask==(1<<ncomp)-1){
  vector<vector<int>>sd(ns);
  for(int j=0;j<ns;j++)for(int i=0;i<(int)catalog.size();i++)if((catalog[i].x&ps[singleP[j]])==catalog[i].x)sd[j].push_back(i);
  int stab=(1<<ng)-1;
  for(int g=0;g<ng;g++)for(int i=0;i<ncomp;i++)for(int j=0;j<min(3,(int)E[i].size());j++)if(image(dom[i][chosen[i]].x[j],g)!=dom[i][chosen[i]].x[j])stab&=~(1<<g);
  assert(stab);singleDFS(ps,mask,0,sd,stab);return;
 }
 int j=-1;for(int i=0;i<ncomp;i++)if(!(mask>>i&1)&&(j<0||cands[i].size()<cands[j].size()))j=i;
 for(int a:cands[j]){
  array<vector<int>,6>next;bool good=true;
  for(int i=0;i<ncomp;i++)if(i!=j&&!(mask>>i&1)){auto&L=next[i];auto&R=compat[j][i][a];for(int b:cands[i])if(R[b])L.push_back(b);if(L.empty()){good=false;break;}}
  if(!good)continue;chosen[j]=a;dfs(apply(ps,j,a),mask|1<<j,next);if(actual||unresolved||timeout)return;
 }
}
int main(int argc,char**argv){
 if(argc!=5)return 2;limit=atof(argv[3]);ifstream cf(argv[1]),in(argv[2]),gs(argv[4]);assert(cf&&in&&gs);gs>>ng;assert(ng==12);for(int g=0;g<ng;g++)for(int i=0;i<81;i++)gs>>GM[g][i];
 for(int i=0;i<27;i++){int x=i;for(int j=2;j>=0;j--)P[i][j]=x%3,x/=3;}
 for(int i=0;i<81;i++){int x=i;for(int j=3;j>=0;j--)Q[i][j]=x%3,x/=3;}
 for(int i=0;i<27;i++)for(int j=0;j<27;j++){for(int k=0;k<3;k++)D[i][j]+=P[i][k]!=P[j][k];if(D[i][j]==3)farP[i]|=V(1)<<j;}
 for(int i=0;i<81;i++)for(int j=0;j<81;j++){for(int k=0;k<4;k++)T[i][j]+=Q[i][k]!=Q[j][k];if(T[i][j]>=2)A2[i]|=U(1)<<j;if(T[i][j]>=3)A3[i]|=U(1)<<j;}
 int m,n;cf>>n;assert(n==12528);for(int i=0;i<n;i++){string q;cf>>q;U x=parse(q);assert(pc(x)==6&&clique(x,6));catalog.push_back({x,adj(x,A2),adj(x,A3)});}
 fill(which,which+27,-1);fill(spos,spos+27,-1);in>>m>>ncomp>>ns;assert(ns>=2&&ns<=5);for(int j=0;j<ns;j++){in>>singleP[j];spos[singleP[j]]=j;}int allhigh=ns;
 for(int i=0;i<ncomp;i++){int k,n;in>>k;allhigh+=k;for(int j=0;j<k;j++){int p;in>>p;assert(which[p]==-1);which[p]=i;E[i].push_back(p);}in>>n;for(int a=0;a<n;a++){Placement v;for(int j=0;j<3;j++){string z;in>>z;v.x[j]=parse(z);v.a[j]=adj(v.x[j],A2);if(j<min(3,k))assert(pc(v.x[j])==6&&clique(v.x[j],6));}for(int j=0;j<k;j++)for(int l=0;l<j;l++){int d=D[E[i][j]][E[i][l]];if(d==1)assert((v.a[j%3]&v.x[l%3])==v.x[l%3]);else if(d==2)assert(!(v.x[j%3]&v.x[l%3]));}dom[i].push_back(v);}}
 assert(allhigh==10&&dom[0].size()==1);for(int j=0;j<ns;j++)assert(which[singleP[j]]<0);
 for(int i=0;i<ncomp;i++)for(int j=0;j<ncomp;j++)if(i!=j){compat[i][j].resize(dom[i].size());for(int a=0;a<(int)dom[i].size();a++){auto&L=compat[i][j][a];L.resize(dom[j].size());for(int b=0;b<(int)dom[j].size();b++){bool ok=true;for(int p=0;p<(int)E[i].size();p++)for(int q=0;q<(int)E[j].size();q++){int d=D[E[i][p]][E[j][q]];assert(d>=2);if(d==2&&(dom[i][a].x[p%3]&dom[j][b].x[q%3]))ok=false;}L[b]=ok;}}}
 array<U,27>ps0;ps0.fill(F);auto ps=apply(ps0,0,0);array<vector<int>,6>cand;for(int i=1;i<ncomp;i++)for(int j=0;j<(int)dom[i].size();j++)if(compat[0][i][0][j])cand[i].push_back(j);
 start=chrono::steady_clock::now();dfs(ps,1,cand);
 cout<<"RESULT mask "<<m<<" status "<<(actual?"CODE":(timeout||unresolved?"UNRESOLVED":"EXCLUDED"))<<" nodes "<<nodes<<" singleton nodes "<<snodes<<" capacity passes "<<passes<<" packnodes "<<packnodes<<" timeout "<<timeout<<" unresolved "<<unresolved<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
