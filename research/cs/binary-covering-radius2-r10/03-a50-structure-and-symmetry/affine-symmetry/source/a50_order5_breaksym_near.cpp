#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int A[50],r[1024],h[1024],maskv[1024],N=1024,H,full;bool inA[1024];
U endpoints[1024];vector<int>C;int miss[30],id;long long pp,qq,tests,protpass,dp;int bestremaining;vector<int>addv,bestv;int maxk;bool found;int targetfree;int globalnear=1024;
int bit(int x){return h[x]<0?0:1<<h[x];}
bool check(const vector<int>&B){
 tests++;int k=B.size(),R[1024];copy(r,r+1024,R);U ep[1024];copy(endpoints,endpoints+1024,ep);
 for(int i=0;i<k;i++){for(int j=0;j<50;j++){int d=B[i]^A[j];R[d]++;ep[d]|=1ULL<<j;}for(int j=0;j<i;j++)R[B[i]^B[j]]++;}
 U protect=0;for(int d=1;d<1024;d++){if(!R[d])return false;if(R[d]==1)protect|=ep[d];}
 U free=((1ULL<<50)-1)^protect;int n=__builtin_popcountll(free);bestremaining=max(bestremaining,n);
 if(n>=k-1){
  // Minimize the missing syndromes of a 50-point subset by deleting k-1
  // unprotected old points, then optimally choosing the final old deletion.
  vector<int>rm0;bool got=false;
  function<void(U,int)> near=[&](U l,int q){if(got)return;if(!q){
    int holes=0;for(int d=1;d<1024;d++)holes+=!R[d];if(holes>=globalnear)return;
    for(int i=0;i<50;i++)if(find(rm0.begin(),rm0.end(),i)==rm0.end()){
     int loss=0;for(int j=0;j<50;j++)if(i!=j&&find(rm0.begin(),rm0.end(),j)==rm0.end())loss+=R[A[i]^A[j]]==1;
     for(int b:B)loss+=R[A[i]^b]==1;
     if(holes+loss<globalnear){globalnear=holes+loss;cout<<"NEAR "<<globalnear<<" id "<<id<<" ";for(int j=0;j<50;j++)if(i!=j&&find(rm0.begin(),rm0.end(),j)==rm0.end())cout<<A[j]<<" ";for(int b:B)cout<<b<<" ";cout<<endl;
       if(!globalnear){got=true;return;}
     }
    }return;}
   while(__builtin_popcountll(l)>=q){int i=__builtin_ctzll(l);l&=l-1;
    for(int j=0;j<50;j++)if(j!=i&&find(rm0.begin(),rm0.end(),j)==rm0.end())R[A[i]^A[j]]--;
    for(int b:B)R[A[i]^b]--;rm0.push_back(i);near(l,q-1);rm0.pop_back();
    for(int j=0;j<50;j++)if(j!=i&&find(rm0.begin(),rm0.end(),j)==rm0.end())R[A[i]^A[j]]++;
    for(int b:B)R[A[i]^b]++;
   }
  };near(free,k-1);if(got)return true;
 }
 if(n<k)return false;protpass++;
 vector<int>rm;bool success=false;
 function<void(U,int)> dfs=[&](U left,int l){if(success)return;if(!l){success=true;return;}
 while(__builtin_popcountll(left)>=l){int i=__builtin_ctzll(left);left&=left-1;int a=A[i]; bool ok=true;
 for(int j=0;j<50;j++)if(j!=i&&find(rm.begin(),rm.end(),j)==rm.end()){int d=a^A[j];if(--R[d]==0)ok=false;}
 for(int b:B)if(--R[a^b]==0)ok=false;
 if(ok){rm.push_back(i);dfs(left,l-1);if(success)return;rm.pop_back();}
 for(int j=0;j<50;j++)if(j!=i&&find(rm.begin(),rm.end(),j)==rm.end())R[a^A[j]]++;
 for(int b:B)R[a^b]++;
 }};
 dfs(free,k);
 if(success){cout<<"WITNESS "<<id<<" ";for(int i=0;i<50;i++)if(find(rm.begin(),rm.end(),i)==rm.end())cout<<A[i]<<" ";for(int b:B)cout<<b<<" ";cout<<endl;}return success;
}

int mul(int a,int b){int x=0;while(b){if(b&1)x^=a;b>>=1;a<<=1;if(a&16)a^=19;}return x;}
int tr(int x){return (x&768)|mul(x&15,8)|(mul(x>>4&15,8)<<4);}
int vis[1024];long long branches[6];set<vector<int>>endsets;
int score(int p,const vector<int>&S){int z=maskv[p];for(int a:S)z|=bit(a^p);return z;}
bool rootrep(int p,int q=-1){int x=p,y=q;for(int j=1;j<5;j++){x=tr(x);if(q<0){if(x<p)return false;}else{y=tr(y);if(minmax(x,y)<minmax(p,q))return false;}}return true;}


using Bits=bitset<1024>;
Bits oldhit[1024];
U origNeed[50],hitMask[1024][50];int maxhit[50],u0[1024],u1[1024];
long long finishcalls,finishbefore,finishafter,earlydead;
void residual(const vector<int>&S,U*need){
 copy(origNeed,origNeed+50,need);
 for(int p:S)for(int i=0;i<50;i++)need[i]&=~hitMask[p][i];
 for(int j=0;j<(int)S.size();j++)for(int k=0;k<j;k++){int d=S[j]^S[k];if(u0[d]>=0){int i=u0[d],q=u1[d];need[i]&=~(1ULL<<q);need[q]&=~(1ULL<<i);}}
}
bool finish_one(vector<int>&S,int missing){
 finishcalls++;
 Bits candidate;for(int p:C)if(!vis[p])candidate.set(p);
 for(int z=missing;z;z&=z-1){int d=miss[__builtin_ctz((unsigned)z)];Bits b=oldhit[d];for(int x:S)b.set(x^d);candidate&=b;if(candidate.none())return false;}
 finishbefore+=candidate.count();
 U need[50];residual(S,need);int base=0,possible=0;vector<int>vi;
 for(int i=0;i<50;i++)if(!need[i])base++;else if(__builtin_popcountll(need[i])<=maxhit[i]+(int)S.size()){possible++;vi.push_back(i);}
 if(base+possible<targetfree){earlydead++;return false;}
 for(int p=candidate._Find_first();p<1024;p=candidate._Find_next(p)){
  int alive=base;
  for(int i:vi){
   U m=need[i]&~hitMask[p][i];
   if(m){for(int x:S){int d=p^x;if(u0[d]==i)m&=~(1ULL<<u1[d]);else if(u1[d]==i)m&=~(1ULL<<u0[d]);}}
   if(!m)alive++;
  }
  if(alive<targetfree)continue;finishafter++;
  vector<int>B=S;B.push_back(p);sort(B.begin(),B.end());if(!endsets.insert(B).second)continue;
  if(check(B))return true;
 }
 return false;
}
bool rec(vector<int>&S,int missing,int left){
 branches[S.size()]++;
 if(left==1)return finish_one(S,missing);
 if(!missing){if(left)return false;vector<int>B=S;sort(B.begin(),B.end());if(!endsets.insert(B).second)return false;return check(B);}
 if(!left)return false;
 vector<int>singles[30];int maxc=0;
 U req[50];residual(S,req);int possible=0;for(int i=0;i<50;i++)if(__builtin_popcountll(req[i])<=left*(maxhit[i]+(int)S.size())+left*(left-1)/2)possible++;
 if(possible<targetfree){earlydead++;return false;}
 // Each future point covers at most maxc holes through existing points;
 // at most binom(left,2) additional holes arise through future mutual pairs.
 for(int p:C)if(!vis[p]){int z=score(p,S)&missing;maxc=max(maxc,__builtin_popcount((unsigned)z));while(z){int b=__builtin_ctz((unsigned)z);singles[b].push_back(p);z&=z-1;}}
 if(left*maxc+left*(left-1)/2<__builtin_popcount((unsigned)missing))return false;
 int h0=__builtin_ctz((unsigned)missing);
 if(S.empty() && h[512]>=0)h0=h[512];
 else for(int m=missing;m;m&=m-1){int b=__builtin_ctz((unsigned)m);if(singles[b].size()<singles[h0].size())h0=b;}
 int d=miss[h0];bool root=S.empty();
 for(int p:singles[h0]){if(root&&!rootrep(p))continue;int m=missing&~score(p,S);S.push_back(p);vis[p]=1;if(rec(S,m,left-1))return true;vis[p]=0;S.pop_back();}
 for(int p:C){int q=p^d;if(p>=q||inA[q]||vis[p]||vis[q]||(root&&!rootrep(p,q)))continue;
  int m=missing&~(score(p,S)|score(q,S)|bit(p^q));
  S.push_back(p);S.push_back(q);vis[p]=vis[q]=1;if(rec(S,m,left-2))return true;vis[p]=vis[q]=0;S.pop_back();S.pop_back();
 }
 return false;
}
int main(int argc,char**argv){maxk=atoi(argv[1]);targetfree=maxk-1;int limit=atoi(argv[2]);id=0;while(id<limit&&cin>>A[0]){
 for(int i=1;i<50;i++)cin>>A[i];id++;fill(r,r+1024,0);fill(inA,inA+1024,false);fill(endpoints,endpoints+1024,0);for(int i=0;i<50;i++){inA[A[i]]=true;for(int j=0;j<i;j++){int d=A[i]^A[j];r[d]++;endpoints[d]=(1ULL<<i)|(1ULL<<j);}}
 for(int x:A)assert(inA[tr(x)]);
 fill(h,h+1024,-1);H=0;for(int d=1;d<1024;d++)if(!r[d]){h[d]=H;miss[H++]=d;}
 if(H>20||h[512]<0){cerr<<"unsupported holes\n";continue;}full=(1<<H)-1;C.clear();for(int p=0;p<1024;p++)if(!inA[p]){C.push_back(p);int m=0;for(int x:A)m|=bit(p^x);maskv[p]=m;}
 for(int d=1;d<1024;d++){oldhit[d].reset();for(int a:A)oldhit[d].set(a^d);}fill(origNeed,origNeed+50,0);fill(u0,u0+1024,-1);fill(u1,u1+1024,-1);fill(maxhit,maxhit+50,0);memset(hitMask,0,sizeof(hitMask));
 for(int i=0;i<50;i++)for(int j=0;j<i;j++)if(r[A[i]^A[j]]==1){int d=A[i]^A[j];u0[d]=i;u1[d]=j;origNeed[i]|=1ULL<<j;origNeed[j]|=1ULL<<i;}
 for(int p:C){for(int a:A){int d=p^a;if(u0[d]>=0){int i=u0[d],j=u1[d];hitMask[p][i]|=1ULL<<j;hitMask[p][j]|=1ULL<<i;}}for(int i=0;i<50;i++)maxhit[i]=max(maxhit[i],__builtin_popcountll(hitMask[p][i]));}
 finishcalls=finishbefore=finishafter=earlydead=0;fill(vis,vis+1024,0);fill(branches,branches+6,0);tests=protpass=0;bestremaining=0;endsets.clear();vector<int>S;found=rec(S,full,maxk);
 cerr<<"id "<<id<<" holes "<<H<<" calls ";for(int j=0;j<=maxk;j++)cerr<<branches[j]<<",";cerr<<" earlydead "<<earlydead<<" finishcalls "<<finishcalls<<" before "<<finishbefore<<" after "<<finishafter<<" fullcover "<<tests<<" protectedpass "<<protpass<<" maxremovable "<<bestremaining<<" found "<<found<<endl;if(found)return 0;
 }}
