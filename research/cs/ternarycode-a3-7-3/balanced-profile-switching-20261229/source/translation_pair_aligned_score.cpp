// Exact one-extra augmentation over every ternary translation of the three
// verified 99-code seeds. Reuse conflict masks via translation equivariance.
// Perfect matching -> implication reachability; Hall deficiency or feasible
// extra yields an independently checked 100-word code.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;constexpr int N=2187;int F[N][7];unsigned pack[N];static uint16_t plus3[N][N];int neg[N];static bool bad[N][N];W G[100],reach[100],ALL;int M[100],n;vector<int>L,R,com;int lmap[99],rmap[99],Lold[99],Rold[99];bool inU[N];uint64_t pairs,eligible,commonSkip,bothSkip,signClasses,transRepresentatives,strongSkip;struct Sc{int score,overlap;vector<int>A,B;bool operator<(const Sc&o)const{return tie(score,overlap)<tie(o.score,o.overlap);}};vector<Sc>scores;static uint16_t signmap[128][N];
int low(W x){return U(x)?__builtin_ctzll(U(x)):64+__builtin_ctzll(U(x>>64));}
int hd(int a,int b){unsigned x=pack[a]^pack[b];return __builtin_popcount((x|(x>>1))&0x5555);}
bool aug(int i,W&seen,W B){W q=G[i]&B&~seen;while(q){int j=low(q);q&=q-1;if(seen>>j&1)continue;seen|=W(1)<<j;if(M[j]<0||aug(M[j],seen,B)){M[j]=i;return true;}}return false;}
void save(vector<int>A){assert(A.size()>=100);A.resize(100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(!bad[A[i]][A[j]]);ofstream o("/tmp/a373-ANSWER.txt");for(int w:A){for(int v:F[w])o<<v;o<<"\n";}cout<<"ANSWER VERIFIED"<<endl;exit(0);}
void matchingOutput(){int inv[100];fill(inv,inv+n,-1);for(int j=0;j<n;j++)if(M[j]>=0)inv[M[j]]=j;W a=0,b=0,q=0;for(int i=0;i<n;i++)if(inv[i]<0)a|=W(1)<<i;q=a;while(q){int i=low(q);q&=q-1;W z=G[i]&~b;if(inv[i]>=0)z&=~(W(1)<<inv[i]);for(;z;z&=z-1){int j=low(z);b|=W(1)<<j;if(M[j]>=0&&!(a>>M[j]&1)){a|=W(1)<<M[j];q|=W(1)<<M[j];}}}vector<int>ans=com;for(W q=a;q;q&=q-1)ans.push_back(L[low(q)]);for(W q=ALL&~b;q;q&=q-1)ans.push_back(R[low(q)]);save(ans);}
int pcw(W x){return __builtin_popcountll(U(x))+__builtin_popcountll(U(x>>64));}
bool loss1(W l,W r){if(pcw(l&r)>1)return false;W A=ALL&~l,B=ALL&~r;int limit=pcw(A)+pcw(B)-n+1;if(limit<0)return false;if(limit>=min(pcw(A),pcw(B)))return true;int sz=pcw(A&B);for(int j=0;j<n;j++)M[j]=((A&B)>>j&1)?j:-1;for(W q=A&~B;q;q&=q-1){W seen=0;if(aug(low(q),seen,B)&&++sz>limit)return false;}return true;}
void test(const vector<int>&A,const vector<int>&B,const vector<W>&aMask,const vector<W>&bMask,int t){
 int aidx[N];fill(aidx,aidx+N,-1);memset(inU,0,sizeof inU);for(int i=0;i<99;i++)aidx[A[i]]=i,inU[A[i]]=true;
 W commonA=0;L.clear();R.clear();com.clear();fill(lmap,lmap+99,-1);fill(rmap,rmap+99,-1);
 for(int j=0;j<99;j++){int w=plus3[B[j]][t];inU[w]=true;if(aidx[w]>=0){commonA|=W(1)<<aidx[w];com.push_back(w);}else{Rold[R.size()]=j;R.push_back(w);}}
 for(int i=0;i<99;i++)if(!(commonA>>i&1)){lmap[i]=L.size();Lold[L.size()]=i;L.push_back(A[i]);}
 n=L.size();assert(n==(int)R.size());if(!n)return;ALL=(W(1)<<n)-1;pairs++;
 for(int i=0;i<n;i++){G[i]=0;for(int j=0;j<n;j++)if(bad[L[i]][R[j]])G[i]|=W(1)<<j;}fill(M,M+n,-1);int size=0;for(int i=0;i<n;i++){W seen=0;size+=aug(i,seen,ALL);}if(size<n)matchingOutput();
 auto tmp=R;int ro[99];copy(Rold,Rold+n,ro);for(int j=0;j<n;j++){R[M[j]]=tmp[j];Rold[M[j]]=ro[j];rmap[ro[j]]=M[j];}
 for(int i=0;i<n;i++){G[i]=0;for(int j=0;j<n;j++)if(bad[L[i]][R[j]])G[i]|=W(1)<<j;reach[i]=G[i];assert(reach[i]>>i&1);}
 for(int k=0;k<n;k++)for(int i=0;i<n;i++)if(reach[i]>>k&1)reach[i]|=reach[k];
 bool strong=true;for(int i=0;i<n;i++)if(reach[i]!=ALL){strong=false;break;}if(strong){strongSkip++;return;}

 int near=0;bool scoring=com.size()>=50;
 for(int w=0;w<N;w++)if(!inU[w]){
  W a=aMask[w];int nc=pcw(a&commonA);if(nc>0&&!scoring){commonSkip++;continue;}if(nc>1){commonSkip++;continue;}W left=0,right=0;a&=~commonA;if(!nc)eligible++;
  while(a){int i=low(a);a&=a-1;assert(lmap[i]>=0);left|=W(1)<<lmap[i];}
  W b=bMask[plus3[w][neg[t]]];while(b){int j=low(b);b&=b-1;if(rmap[j]>=0)right|=W(1)<<rmap[j];}
  W cl=0;for(W q=right;q;q&=q-1){cl|=reach[low(q)];if(cl&left)break;}
  if(!nc&&!(cl&left)){vector<int>ans=com;for(int i=0;i<n;i++)ans.push_back((cl>>i&1)?L[i]:R[i]);ans.push_back(w);save(ans);}
  if(scoring&&((nc==1&&!(cl&left))||(!nc&&loss1(left,right))))near++;
 }
 if(scoring&&near){vector<int>Q;for(int w:B)Q.push_back(plus3[w][t]);scores.push_back({near,(int)com.size(),A,Q});}

}
int main(int argc,char**argv){for(int i=0;i<N;i++){int q=i;for(int j=6;j>=0;j--){F[i][j]=q%3;pack[i]|=unsigned(q%3)<<(2*j);q/=3;}int v=0;for(int x:F[i])v=3*v+(3-x)%3;neg[i]=v;}
 for(int i=0;i<N;i++)for(int j=0;j<N;j++){int z=0;for(int k=0;k<7;k++)z=3*z+(F[i][k]+F[j][k])%3;plus3[i][j]=z;bad[i][j]=hd(i,j)<3;}
 int s;cin>>s;vector<vector<int>>P(s,vector<int>(99));vector<vector<W>>m(s,vector<W>(N));for(int a=0;a<s;a++){for(int&w:P[a])cin>>w;for(int i=0;i<N;i++){for(int j=0;j<99;j++)if(bad[i][P[a][j]])m[a][i]|=W(1)<<j;assert(m[a][i]);}}

 for(int g=0;g<128;g++)for(int w=0;w<N;w++){int z=0;for(int j=0;j<7;j++)z=3*z+((g>>j&1)?(3-F[w][j])%3:F[w][j]);signmap[g][w]=z;}

 int limit=argc>1?stoi(argv[1]):32;int shorts=argc>2?stoi(argv[2]):3;
 vector<array<int,7>>perm;array<int,7>p{0,1,2,3,4,5,6};do{perm.push_back(p);}while(next_permutation(p.begin(),p.end()));
 auto linear=[&](int w,const array<int,7>&p){int q=0;for(int j=0;j<7;j++)q=3*q+F[w][p[j]];return q;};
 auto correlate=[&](const vector<int>&A,const vector<int>&B){array<int,N>cnt{};for(int a:A)for(int b:B)cnt[plus3[a][neg[b]]]++;return cnt;};
 auto start=chrono::steady_clock::now();for(int i=0;i<s;i++)for(int j=i;j<s;j++){
  vector<pair<int,int>>ranked;vector<int>Q(99);
  for(int k=0;k<(int)perm.size();k++){for(int a=0;a<99;a++)Q[a]=linear(P[j][a],perm[k]);auto cnt=correlate(P[i],Q);int best=0;for(int c:cnt)if(c<99)best=max(best,c);ranked.push_back({best,k});}
  sort(ranked.begin(),ranked.end(),greater<pair<int,int>>());
  set<vector<int>>seenAligned,seenAnchor;int pick=0,maxov=0;uint64_t before=pairs;
  for(auto[score,k]:ranked){if(pick>=limit)break;vector<int>B(99);for(int a=0;a<99;a++)B[a]=linear(P[j][a],perm[k]);auto cnt=correlate(P[i],B);int bestt=-1;for(int t=0;t<N;t++)if(cnt[t]==score){bestt=t;break;}assert(bestt>=0);vector<int>canon;for(int a:B)canon.push_back(plus3[a][bestt]);sort(canon.begin(),canon.end());if(!seenAnchor.insert(canon).second)continue;pick++;
   array<int,7>inv;for(int a=0;a<7;a++)inv[perm[k][a]]=a;vector<int>invmap(N);for(int w=0;w<N;w++)invmap[w]=linear(w,inv);
   for(int g=0;g<128;g++){for(int a=0;a<99;a++)Q[a]=signmap[g][B[a]];auto cnt2=correlate(P[i],Q);vector<pair<int,int>>res;for(int t=0;t<N;t++)if(cnt2[t]<99)res.push_back({cnt2[t],t});
    partial_sort(res.begin(),res.begin()+min(shorts,(int)res.size()),res.end(),greater<pair<int,int>>());vector<W>M0(N);for(int w=0;w<N;w++)M0[w]=m[j][invmap[signmap[g][w]]];
    for(int a=0;a<shorts&&a<(int)res.size();a++){auto[ov,t]=res[a];maxov=max(maxov,ov);vector<int>full;for(int w:Q)full.push_back(plus3[w][t]);sort(full.begin(),full.end());if(!seenAligned.insert(full).second)continue;test(P[i],Q,m[i],M0,t);}
   }
  }
  cout<<i<<" "<<j<<" permutations "<<pick<<" max overlap "<<maxov<<" exact aligned pairs "<<pairs-before<<" cumulative "<<pairs<<" strongskip "<<strongSkip<<" extras "<<eligible<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 sort(scores.begin(),scores.end(),[](const Sc&a,const Sc&b){return b<a;});ofstream o("/tmp/a373-translation-aligned-scored.txt");for(int i=0;i<min(300,(int)scores.size());i++){auto &r=scores[i];o<<r.score<<" "<<r.overlap;for(int w:r.A)o<<" "<<w;for(int w:r.B)o<<" "<<w;o<<"\n";}cout<<"scored "<<scores.size()<<" max near-one "<<(scores.empty()?0:scores[0].score)<<endl;

}
