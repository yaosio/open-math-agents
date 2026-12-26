#include <bits/stdc++.h>
using namespace std;
const int N=1024;vector<int>S,A;bool isS[N],isA[N];int c0[N],cov[N],need[51];vector<int>owners[N],uniq[51];mt19937 rng(42);
void upd(int g,int d){int was=cov[g];cov[g]+=d;if(!was&&cov[g])for(int i:owners[g])--need[i];if(was&&!cov[g])for(int i:owners[g])++need[i];}
void add(int x){assert(!isS[x]&&!isA[x]);for(int y:S)upd(x^y,1);for(int y:A)upd(x^y,1);A.push_back(x);isA[x]=true;}
void rem(int i){int x=A[i];swap(A[i],A.back());A.pop_back();isA[x]=false;for(int y:S)upd(x^y,-1);for(int y:A)upd(x^y,-1);}

using B=array<uint64_t,16>;
inline void setbit(B&b,int x){b[x>>6]|=1ULL<<(x&63);}
inline bool bit(const B&b,int x){return b[x>>6]>>(x&63)&1;}
int T,Q,F,quot[N],pops[16],target[16],wa,wb;vector<int>missing,removed,kept,sol;
int exact_score(){
 // Select a flexible prospective deletion pool using the unique
 // original-edge deficit, then optimize all deletion combinations
 // within this pool exactly. This is a local heuristic, not a
 // global bound or proof.
 
 vector<pair<int,int>> rank[16];for(int i=0;i<51;i++)rank[quot[S[i]]].emplace_back(need[i],i);for(auto& R:rank)sort(R.begin(),R.end());
 int addn[16]={};for(int x:A)addn[quot[x]]++;
 int rn[16],kn[16]={};for(int i=0;i<16;i++){rn[i]=pops[i]+addn[i]-target[i];assert(0<=rn[i]&&rn[i]<=pops[i]);}
 // Allow Q extra retained choices across high-removal groups.
 int extra=0;while(extra<Q){int g=-1;double best=0;for(int i=0;i<16;i++)if(rn[i]&&rn[i]+kn[i]<pops[i]){double gain=double(rn[i])/(kn[i]+1);if(gain>best){g=i;best=gain;}}if(g<0)break;kn[g]++;extra++;}
 vector<int>E,ret=A;vector<bool> eligible(51);vector<int>qs;
 for(int g=0;g<16;g++)for(int i=0;i<rn[g]+kn[g];i++){E.push_back(S[rank[g][i].second]);eligible[rank[g][i].second]=true;qs.push_back(g);}
 for(int i=0;i<51;i++)if(!eligible[i])ret.push_back(S[i]);
 int n=E.size();
 B C{};setbit(C,0);for(int i=0;i<(int)ret.size();i++)for(int j=0;j<i;j++)setbit(C,ret[i]^ret[j]);
 B G[25]{};for(int i=0;i<n;i++)for(int x:ret)setbit(G[i],x^E[i]);
 int best=1025; B bestB{};vector<int>bestK;
 auto eval=[&](const vector<int>&K){
  B W=C;for(int a:K)for(int j=0;j<16;j++)W[j]|=G[a][j];
  for(int i=0;i<(int)K.size();i++)for(int j=0;j<i;j++)setbit(W,E[K[i]]^E[K[j]]);
  int unc=0;for(auto u:W)unc+=64-__builtin_popcountll(u);
  if(unc<best){best=unc;bestK=K;bestB=W;}
 };
 
 vector<int>K;function<void(int,int)> dfs=[&](int i,int l){if(!l){eval(K);return;}for(int j=i;j<=n-l;j++)if(kn[qs[j]]){--kn[qs[j]];K.push_back(j);dfs(j+1,l-1);K.pop_back();++kn[qs[j]];}};dfs(0,extra);

 missing.clear();for(int g=1;g<N;g++)if(!bit(bestB,g))missing.push_back(g);
 kept=ret;removed.clear();for(int i=0;i<n;i++)if(find(bestK.begin(),bestK.end(),i)!=bestK.end())kept.push_back(E[i]);else removed.push_back(E[i]);
 assert(kept.size()==50);return best;
}
int main(int argc,char**argv){T=atoi(argv[1]);Q=atoi(argv[2]);int iters=atoi(argv[3]);if(argc>4)rng.seed(atoi(argv[4]));F=atoi(argv[5]);int x;while(cin>>x)S.push_back(x);assert(S.size()==51);for(int x:S)isS[x]=true;vector<int>D={0};for(int b:{20,32,64,130,257,512}){int m=D.size();for(int i=0;i<m;i++)D.push_back(D[i]^b);}for(int x=0;x<N;x++){quot[x]=N;for(int d:D)quot[x]=min(quot[x],x^d);assert(quot[x]<16);}
 for(int x:S)pops[quot[x]]++;for(int i=0;i<16;i++)target[i]=pops[i]?8:0;wa=3;wb=5;target[wa]=1;if(F==1)target[8]=9;else target[wb]=1;
 for(int i=0;i<51;i++)for(int j=0;j<i;j++)c0[S[i]^S[j]]++;
 for(int i=0;i<51;i++)for(int j=0;j<i;j++){int g=S[i]^S[j];if(c0[g]==1){owners[g]={i,j};uniq[i].push_back(g);uniq[j].push_back(g);need[i]++;need[j]++;}}
 vector<vector<int>> top(51);for(int i=0;i<51;i++){vector<pair<int,int>> lst;for(int x=0;x<N;x++)if(!isS[x]){int n=0;for(int g:uniq[i])n+=isS[x^g];lst.emplace_back(n,x);}sort(lst.rbegin(),lst.rend());for(auto[n,x]:lst)if(n>0)top[i].push_back(x);}
 int best=INT_MAX,now=0;auto start=chrono::steady_clock::now();vector<int>bestS;
 for(int k=0;k<iters;k++){
  if(k%20000==0){while(!A.empty())rem(0);for(int w:{wa,wb})if(target[w]){int x;do{x=rng()%N;}while(quot[x]!=w||isA[x]);add(x);}while((int)A.size()<T){int i=rng()%51;int x=top[i][rng()%min(20,(int)top[i].size())];int ins=0;for(int z:A)ins+=quot[z]==quot[x];if(!isA[x]&&pops[quot[x]]&&ins<target[quot[x]])add(x);}now=exact_score();}
  int p=rng()%T,old=A[p];rem(p);int y;vector<int>OM=missing,OK=kept,OR=removed;
  if(rng()%10<8&&!OM.empty()){
   int g=OM[rng()%OM.size()];int count=0;do{y=g^OK[rng()%OK.size()];if(++count==100){y=rng()%N;break;}}while(isS[y]||isA[y]);
   if(isS[y]||isA[y])do{y=rng()%N;}while(isS[y]||isA[y]);
  }else do{y=rng()%N;}while(isS[y]||isA[y]);
  if(!pops[quot[old]]){if(quot[y]!=quot[old])do{y=rng()%N;}while(quot[y]!=quot[old]||isA[y]);}else if(!pops[quot[y]])do{y=rng()%N;}while(!pops[quot[y]]||isS[y]||isA[y]);int ins=0;for(int x:A)ins+=quot[x]==quot[y];if(ins>=target[quot[y]])y=old;add(y);int val=exact_score();
  if(val<best){best=val;bestS=kept;cerr<<"best "<<best<<" iteration "<<k<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" A ";for(int x:A)cerr<<x<<",";cerr<<" R ";for(int x:removed)cerr<<x<<",";cerr<<endl;}
  if(!val){cout<<"FOUND ";for(int x:kept)cout<<x<<" ";cout<<endl;return 0;}
  double temp=0.4+3.5*(1.-(k%20000)/20000.);
  if(val<=now||generate_canonical<double,32>(rng)<exp((now-val)/temp))now=val;else{rem(T-1);add(old);missing=move(OM);kept=move(OK);removed=move(OR);}
 }
 cerr<<"done "<<best<<endl;for(int x:bestS)cout<<x<<" ";cout<<endl;
}
