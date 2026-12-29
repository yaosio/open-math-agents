// Exact k-extra augmentation of a fixed two-parent 99-code union.
// Each matched pair is a slot. Lost-slot budget k-1. After restricting
// vertices blocked by chosen extras, use existing matched edges then only
// at most k-1 augmenting paths to test the exact independent-set cap.
// Search compatible extra cliques with monotone lost-slot pruning.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;const int N=2187;unsigned F[N];static bool conflict[N][N];int n,K;U G[64],ALL;int M[64],Rmate[64];vector<int>L,R,common;bool inUnion[N];uint64_t singleTests,pairTests,triTests,nodes;long long tested;int low(U x){return __builtin_ctzll(x);}int pc(U x){return __builtin_popcountll(x);}int pcw(W x){return pc(U(x))+pc(U(x>>64));}
int hd(int a,int b){unsigned z=F[a]^F[b];return __builtin_popcount((z|(z>>1))&0x5555);}
bool augment(int i,U&seen,U available){U q=G[i]&available&~seen;while(q){int j=low(q);q&=q-1;if(seen>>j&1)continue;seen|=U(1)<<j;if(M[j]<0||augment(M[j],seen,available)){M[j]=i;return true;}}return false;}
bool permit(W c,U l,U r,int budget){int cb=pcw(c);if(cb+pc(l&r)>budget)return false;int t=budget-cb;U A=ALL&~l,B=ALL&~r;int limit=pc(A)+pc(B)-n+t;if(limit<0)return false;if(limit>=min(pc(A),pc(B)))return true;
 int sz=pc(A&B);for(int j=0;j<n;j++)M[j]=((A&B)>>j&1)?j:-1;
 for(U q=A&~B;q;q&=q-1){U seen=0;if(augment(low(q),seen,B)&&++sz>limit)return false;}
 return true;
}
struct Cand{int w;W c;U l,r;};vector<Cand>C;vector<vector<U>>adj;vector<int>chosen;
void output(W cb,U l,U r){U A=ALL&~l,B=ALL&~r;for(int j=0;j<n;j++)M[j]=-1;for(U q=A;q;q&=q-1){U seen=0;augment(low(q),seen,B);}
 int inverse[64];fill(inverse,inverse+n,-1);for(int j=0;j<n;j++)if(M[j]>=0)inverse[M[j]]=j;
 U seenL=0,seenR=0,pending=0;for(U q=A;q;q&=q-1)if(inverse[low(q)]<0)seenL|=U(1)<<low(q);pending=seenL;
 while(pending){int i=low(pending);pending&=pending-1;U q=G[i]&B&~seenR;if(inverse[i]>=0)q&=~(U(1)<<inverse[i]);for(;q;q&=q-1){int j=low(q);seenR|=U(1)<<j;if(M[j]>=0&&!(seenL>>M[j]&1)){seenL|=U(1)<<M[j];pending|=U(1)<<M[j];}}}
 vector<int>ans;for(int i=0;i<(int)common.size();i++)if(!(cb>>i&1))ans.push_back(common[i]);for(U q=seenL;q;q&=q-1)ans.push_back(L[low(q)]);for(U q=B&~seenR;q;q&=q-1)ans.push_back(R[low(q)]);for(int i:chosen)ans.push_back(C[i].w);assert(ans.size()>=100);ans.resize(100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(!conflict[ans[i]][ans[j]]);ofstream f("/tmp/a373-ANSWER.txt");for(int w:ans){int d[7];for(int j=6;j>=0;j--)d[j]=w%3,w/=3;for(int x:d)f<<x;f<<"\n";}cout<<"ANSWER VERIFIED"<<endl;exit(0);
}
bool bit(const vector<U>&P,int i){return P[i/64]>>(i%64)&1;}void clear(vector<U>&P,int i){P[i/64]&=~(U(1)<<(i%64));}
void dfs(vector<U>P,W c,U l,U r,int need){
 ++nodes;if(!need){output(c,l,r);return;}int nP=0;for(U q:P)nP+=pc(q);if(nP<need)return;
 for(int i=0;i<(int)C.size();i++)if(bit(P,i)){clear(P,i);auto x=C[i];W cc=c|x.c;U ll=l|x.l,rr=r|x.r;++triTests;if(!permit(cc,ll,rr,K-1))continue;chosen.push_back(i);auto Q=P;for(int j=0;j<(int)P.size();j++)Q[j]&=adj[i][j];dfs(Q,cc,ll,rr,need-1);chosen.pop_back();}
}
void run(vector<int>A,vector<int>B){
 memset(inUnion,0,sizeof inUnion);common.clear();L.clear();R.clear();for(int w:A)inUnion[w]=true;for(int w:B){if(inUnion[w])common.push_back(w);else R.push_back(w);}for(int w:A)if(find(common.begin(),common.end(),w)==common.end())L.push_back(w);for(int w:B)inUnion[w]=true;n=L.size();assert(n==(int)R.size()&&n>0&&n<=63);ALL=(U(1)<<n)-1;
 for(int i=0;i<n;i++){G[i]=0;for(int j=0;j<n;j++)if(conflict[L[i]][R[j]])G[i]|=U(1)<<j;}fill(M,M+n,-1);for(int i=0;i<n;i++){U seen=0;assert(augment(i,seen,ALL));}auto tmp=R;for(int j=0;j<n;j++)R[M[j]]=tmp[j];for(int i=0;i<n;i++){G[i]=0;for(int j=0;j<n;j++)if(conflict[L[i]][R[j]])G[i]|=U(1)<<j;assert(G[i]>>i&1);}
 C.clear();for(int w=0;w<N;w++)if(!inUnion[w]){W c=0;for(int j=0;j<(int)common.size();j++)if(conflict[w][common[j]])c|=W(1)<<j;if(pcw(c)>K-1)continue;U l=0,r=0;for(int j=0;j<n;j++){if(conflict[w][L[j]])l|=U(1)<<j;if(conflict[w][R[j]])r|=U(1)<<j;}singleTests++;if(permit(c,l,r,K-1))C.push_back({w,c,l,r});}
 int words=(C.size()+63)/64;adj.assign(C.size(),vector<U>(words));for(int i=0;i<(int)C.size();i++)for(int j=i+1;j<(int)C.size();j++)if(!conflict[C[i].w][C[j].w]){pairTests++;if(permit(C[i].c|C[j].c,C[i].l|C[j].l,C[i].r|C[j].r,K-1)){adj[i][j/64]|=U(1)<<(j%64);adj[j][i/64]|=U(1)<<(i%64);}}
 vector<U>P(words,~U(0));if(C.size()%64)P.back()=(U(1)<<(C.size()%64))-1;chosen.clear();dfs(P,0,0,0,K);
}
int main(int argc,char**argv){K=stoi(argv[1]);for(int i=0;i<N;i++){int x=i;for(int j=0;j<7;j++)F[i]|=(x%3)<<(2*j),x/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++)conflict[i][j]=hd(i,j)<3;
 int nP;cin>>nP;vector<vector<int>>P(nP,vector<int>(99));for(auto&A:P)for(int&w:A)cin>>w;int threshold=stoi(argv[2]);int cap=stoi(argv[3]);auto start=chrono::steady_clock::now();for(int i=0;i<nP;i++)for(int j=i+1;j<nP;j++){int ov=0;for(int w:P[i])if(find(P[j].begin(),P[j].end(),w)!=P[j].end())ov++;if(ov<threshold||ov==99||99-ov>63)continue;run(P[i],P[j]);tested++;if(tested%25==0)cout<<"pairs "<<tested<<" singleton "<<singleTests<<" pair "<<pairTests<<" deeper "<<triTests<<" nodes "<<nodes<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;if(tested>=cap)goto end;}
end:cout<<"END pairs "<<tested<<" singleton "<<singleTests<<" pair "<<pairTests<<" deeper "<<triTests<<" nodes "<<nodes<<" elapsed "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
