// Exact k-extra augmentation of a fixed two-parent 99-code union.
// Each matched pair is a slot. Lost-slot budget k-1. After restricting
// vertices blocked by chosen extras, use existing matched edges then only
// at most k-1 augmenting paths to test the exact independent-set cap.
// Search compatible extra cliques with monotone lost-slot pruning.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;const int N=2187;unsigned F[N];static bool conflict[N][N];int n,K;W G[100],ALL;int M[100],Rmate[100];vector<int>L,R,common;vector<vector<W>>BM;bool inUnion[N];uint64_t singleTests,pairTests,triTests,nodes,partnerPrune,partnerForced,altPrune,coverPrune,coverChecks;int ALT=2;W trans[4][13][256];long long tested;int low(U x){return __builtin_ctzll(x);}int pc(U x){return __builtin_popcountll(x);}int pcw(W x){return pc(U(x))+pc(U(x>>64));}int loww(W x){return U(x)?low(U(x)):64+low(U(x>>64));}
int hd(int a,int b){unsigned z=F[a]^F[b];return __builtin_popcount((z|(z>>1))&0x5555);}
bool augment(int i,W&seen,W available){W q=G[i]&available&~seen;while(q){int j=loww(q);q&=q-1;if(seen>>j&1)continue;seen|=W(1)<<j;if(M[j]<0||augment(M[j],seen,available)){M[j]=i;return true;}}return false;}
bool permit(W c,W l,W r,int budget){int cb=pcw(c);if(cb+pcw(l&r)>budget)return false;int t=budget-cb;
 for(int a=0;a<ALT;a++){W m=0;for(int j=0;j<(n+7)/8;j++)m|=trans[a][j][(r>>(8*j))&255];if(pcw(l&m)>t){altPrune++;return false;}}W A=ALL&~l,B=ALL&~r;int limit=pcw(A)+pcw(B)-n+t;if(limit<0)return false;if(limit>=min(pcw(A),pcw(B)))return true;
 int sz=pcw(A&B);for(int j=0;j<n;j++)M[j]=((A&B)>>j&1)?j:-1;
 for(W q=A&~B;q;q&=q-1){W seen=0;if(augment(loww(q),seen,B)&&++sz>limit)return false;}
 return true;
}
struct Cand{int w;W c,l,r;};vector<Cand>C;vector<vector<U>>adj,group;vector<int>chosen;
void output(W cb,W l,W r){W A=ALL&~l,B=ALL&~r;for(int j=0;j<n;j++)M[j]=-1;for(W q=A;q;q&=q-1){W seen=0;augment(loww(q),seen,B);}
 int inverse[100];fill(inverse,inverse+n,-1);for(int j=0;j<n;j++)if(M[j]>=0)inverse[M[j]]=j;
 W seenL=0,seenR=0,pending=0;for(W q=A;q;q&=q-1)if(inverse[loww(q)]<0)seenL|=W(1)<<loww(q);pending=seenL;
 while(pending){int i=loww(pending);pending&=pending-1;W q=G[i]&B&~seenR;if(inverse[i]>=0)q&=~(W(1)<<inverse[i]);for(;q;q&=q-1){int j=loww(q);seenR|=W(1)<<j;if(M[j]>=0&&!(seenL>>M[j]&1)){seenL|=W(1)<<M[j];pending|=W(1)<<M[j];}}}
 vector<int>ans;for(int i=0;i<(int)common.size();i++)if(!(cb>>i&1))ans.push_back(common[i]);for(W q=seenL;q;q&=q-1)ans.push_back(L[loww(q)]);for(W q=B&~seenR;q;q&=q-1)ans.push_back(R[loww(q)]);for(int i:chosen)ans.push_back(C[i].w);assert(ans.size()>=100);ans.resize(100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(!conflict[ans[i]][ans[j]]);ofstream f("/tmp/a373-ANSWER.txt");for(int w:ans){int d[7];for(int j=6;j>=0;j--)d[j]=w%3,w/=3;for(int x:d)f<<x;f<<"\n";}cout<<"ANSWER VERIFIED"<<endl;exit(0);
}
bool bit(const vector<U>&P,int i){return P[i/64]>>(i%64)&1;}void clear(vector<U>&P,int i){P[i/64]&=~(U(1)<<(i%64));}
void dfs(vector<U>P,W c,W once,W l,W r,int need){
 ++nodes;if(!need){if(!once)output(c,l,r);return;}int nP=0;for(U q:P)nP+=pc(q);if(nP<need)return;
 // Current union of blocked slots makes additional candidates impossible.
 if(need>=2){nP=0;for(int w=0;w<(int)P.size();w++){U q=P[w];while(q){int b=low(q);q&=q-1;int i=64*w+b;auto x=C[i];if(!permit(c|x.c,l|x.l,r|x.r,K-1))clear(P,i);}nP+=pc(P[w]);}if(nP<need)return;}
 // A deletion-minimal augmentation must hit every common blocker
 // at least twice. Pending once-hit blockers form a tiny set-cover
 // instance. Even ignoring pair compatibility and future new blockers,
 // if <=need available extras can't cover the pending set, prune.
 int m=pcw(once);
 if(m>need&&m<=12&&need>=2){
  ++coverChecks;int ids[12],z=0;for(W q=once;q;q&=q-1)ids[z++]=loww(q);
  int full=(1<<m)-1;vector<unsigned char>seen(full+1,0);int unionmask=0;
  for(int w=0;w<(int)P.size();w++)for(U q=P[w];q;q&=q-1){int i=64*w+low(q),mask=0;for(int k=0;k<m;k++)if(C[i].c>>ids[k]&1)mask|=1<<k;seen[mask]=1;unionmask|=mask;}
  if(unionmask!=full){++coverPrune;return;}
  vector<int>pat;for(int a=1;a<=full;a++)if(seen[a]){bool maximal=true;int rest=full^a;for(int b=rest;b;b=(b-1)&rest)if(seen[a|b]){maximal=false;break;}if(maximal)pat.push_back(a);}
  vector<unsigned char>dp(full+1,127);dp[0]=0;
  for(int a=0;a<=full;a++)if(dp[a]<need)for(int b:pat)dp[a|b]=min<int>(dp[a|b],dp[a]+1);
  if(dp[full]>need){++coverPrune;return;}
 }
 int best=-1,bestn=INT_MAX;for(W q=once;q;q&=q-1){int j=U(q)?low(U(q)):64+low(U(q>>64));int n=0;for(int w=0;w<(int)P.size();w++)n+=pc(P[w]&group[j][w]);if(!n){partnerPrune++;return;}if(n<bestn)bestn=n,best=j;}
 auto Q=P;if(best>=0){partnerForced++;for(int w=0;w<(int)P.size();w++)Q[w]&=group[best][w];}
 for(int w=0;w<(int)Q.size();w++)for(U q=Q[w];q;q&=q-1){int i=64*w+low(q);clear(P,i);auto x=C[i];W cc=c|x.c;W ll=l|x.l,rr=r|x.r;++triTests;
  if(need==1&&!permit(cc,ll,rr,K-1))continue;
  chosen.push_back(i);auto Z=P;for(int j=0;j<(int)P.size();j++)Z[j]&=adj[i][j];dfs(Z,cc,(once&~x.c)|(x.c&~c),ll,rr,need-1);chosen.pop_back();}
}
void run(const vector<int>&A,const vector<int>&B,int pi,int pj){
 memset(inUnion,0,sizeof inUnion);common.clear();L.clear();R.clear();for(int w:A)inUnion[w]=true;for(int w:B){if(inUnion[w])common.push_back(w);else R.push_back(w);}for(int w:A)if(find(common.begin(),common.end(),w)==common.end())L.push_back(w);for(int w:B)inUnion[w]=true;n=L.size();assert(n==(int)R.size()&&n>0&&n<=99);ALL=(W(1)<<n)-1;
 for(int i=0;i<n;i++){G[i]=0;for(int j=0;j<n;j++)if(conflict[L[i]][R[j]])G[i]|=W(1)<<j;}fill(M,M+n,-1);for(int i=0;i<n;i++){W seen=0;assert(augment(i,seen,ALL));}auto tmp=R;for(int j=0;j<n;j++)R[M[j]]=tmp[j];for(int i=0;i<n;i++){G[i]=0;for(int j=0;j<n;j++)if(conflict[L[i]][R[j]])G[i]|=W(1)<<j;assert(G[i]>>i&1);}
 for(int a=0;a<ALT;a++){vector<int>v(n);iota(v.begin(),v.end(),0);mt19937 rng(20261229+a*17);shuffle(v.begin(),v.end(),rng);fill(M,M+n,-1);for(int i:v){W seen=0;assert(augment(i,seen,ALL));}
  for(int j=0;j<(n+7)/8;j++)for(int k=0;k<256;k++){W m=0;for(int b=0;b<8;b++)if((k>>b&1)&&8*j+b<n)m|=W(1)<<M[8*j+b];trans[a][j][k]=m;}
 }
 W mc[99]={},ml[99]={},mr[99]={};int ia[N],ib[N];fill(ia,ia+N,-1);fill(ib,ib+N,-1);for(int i=0;i<99;i++){ia[A[i]]=i;ib[B[i]]=i;}
 for(int j=0;j<(int)common.size();j++)mc[ia[common[j]]]=W(1)<<j;for(int j=0;j<n;j++){ml[ia[L[j]]]=W(1)<<j;mr[ib[R[j]]]=W(1)<<j;}
 C.clear();for(int w=0;w<N;w++)if(!inUnion[w]){W c=0,l=0,r=0;for(W q=BM[pi][w];q;q&=q-1){int j=loww(q);c|=mc[j];l|=ml[j];}if(pcw(c)>K-1)continue;for(W q=BM[pj][w];q;q&=q-1)r|=mr[loww(q)];singleTests++;if(permit(c,l,r,K-1))C.push_back({w,c,l,r});}
 int words=(C.size()+63)/64;adj.assign(C.size(),vector<U>(words));for(int i=0;i<(int)C.size();i++)for(int j=i+1;j<(int)C.size();j++)if(!conflict[C[i].w][C[j].w]){pairTests++;if(permit(C[i].c|C[j].c,C[i].l|C[j].l,C[i].r|C[j].r,K-1)){adj[i][j/64]|=U(1)<<(j%64);adj[j][i/64]|=U(1)<<(i%64);}}
 vector<U>P(words,~U(0));if(C.size()%64)P.back()=(U(1)<<(C.size()%64))-1;group.assign(common.size(),vector<U>(words));
 for(int i=0;i<(int)C.size();i++)for(W q=C[i].c;q;q&=q-1){int j=U(q)?low(U(q)):64+low(U(q>>64));group[j][i/64]|=U(1)<<(i%64);}
 // Remove candidates having an exclusive common blocker with no compatible partner.
 while(true){vector<int>dead;for(int i=0;i<(int)C.size();i++)if(bit(P,i)){for(W q=C[i].c;q;q&=q-1){int j=U(q)?low(U(q)):64+low(U(q>>64));bool ok=false;for(int w=0;w<words;w++)if(P[w]&group[j][w]&adj[i][w]){ok=true;break;}if(!ok){dead.push_back(i);break;}}}if(dead.empty())break;for(int i:dead)clear(P,i);}
 chosen.clear();dfs(P,0,0,0,0,K);
}
int main(int argc,char**argv){K=stoi(argv[1]);for(int i=0;i<N;i++){int x=i;for(int j=0;j<7;j++)F[i]|=(x%3)<<(2*j),x/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++)conflict[i][j]=hd(i,j)<3;
 int nP;cin>>nP;vector<vector<int>>P(nP,vector<int>(99));for(auto&A:P)for(int&w:A)cin>>w;BM.assign(nP,vector<W>(N));for(int p=0;p<nP;p++)for(int w=0;w<N;w++)for(int j=0;j<99;j++)if(conflict[w][P[p][j]])BM[p][w]|=W(1)<<j;int threshold=stoi(argv[2]);int cap=stoi(argv[3]);if(argc>4)ALT=stoi(argv[4]);assert(ALT>=0&&ALT<=4);vector<bitset<N>> PM(nP);for(int i=0;i<nP;i++)for(int w:P[i])PM[i].set(w);auto start=chrono::steady_clock::now();for(int i=0;i<nP;i++)for(int j=i+1;j<nP;j++){if(j<323)continue;int ov=(PM[i]&PM[j]).count();if(ov<threshold||ov==99)continue;run(P[i],P[j],i,j);tested++;if(tested%25==0)cout<<"pairs "<<tested<<" singleton "<<singleTests<<" pair "<<pairTests<<" deeper "<<triTests<<" nodes "<<nodes<<" partnerprune "<<partnerPrune<<" forced "<<partnerForced<<" altprune "<<altPrune<<" coverchecks "<<coverChecks<<" coverprune "<<coverPrune<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;if(tested>=cap)goto end;}
end:cout<<"END pairs "<<tested<<" singleton "<<singleTests<<" pair "<<pairTests<<" deeper "<<triTests<<" nodes "<<nodes<<" partnerprune "<<partnerPrune<<" forced "<<partnerForced<<" altprune "<<altPrune<<" coverchecks "<<coverChecks<<" coverprune "<<coverPrune<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
