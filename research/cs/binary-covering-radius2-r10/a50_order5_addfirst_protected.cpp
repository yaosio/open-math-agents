#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int A[50],r[1024],h[1024],maskv[1024],N=1024,H,full;bool inA[1024];
U endpoints[1024];vector<int>C;int miss[30],id;long long pp,qq,tests,protpass,dp;int bestremaining;vector<int>addv,bestv;int maxk;bool found;
int bit(int x){return h[x]<0?0:1<<h[x];}
bool check(const vector<int>&B){
 tests++;int k=B.size(),R[1024];copy(r,r+1024,R);U ep[1024];copy(endpoints,endpoints+1024,ep);
 for(int i=0;i<k;i++){for(int j=0;j<50;j++){int d=B[i]^A[j];R[d]++;ep[d]|=1ULL<<j;}for(int j=0;j<i;j++)R[B[i]^B[j]]++;}
 U protect=0;for(int d=1;d<1024;d++){if(!R[d])return false;if(R[d]==1)protect|=ep[d];}
 U free=((1ULL<<50)-1)^protect;int n=__builtin_popcountll(free);bestremaining=max(bestremaining,n);if(n<k)return false;protpass++;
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
long long finishcalls,finishbefore,finishafter;
bool finish_one(vector<int>&S,int missing){
 finishcalls++;
 Bits candidate;for(int p:C)if(!vis[p])candidate.set(p);
 for(int z=missing;z;z&=z-1){int d=miss[__builtin_ctz((unsigned)z)];Bits b=oldhit[d];for(int x:S)b.set(x^d);candidate&=b;if(candidate.none())return false;}
 finishbefore+=candidate.count();
 // If many candidates remain, maintain exact necessary old-vertex
 // removability masks: each unique incident direction must gain another pair.
 if(candidate.count()>8){
  int R[1024];copy(r,r+1024,R);U ep[1024];copy(endpoints,endpoints+1024,ep);
  for(int i=0;i<(int)S.size();i++){for(int j=0;j<50;j++){int d=S[i]^A[j];R[d]++;ep[d]|=1ULL<<j;}for(int j=0;j<i;j++)R[S[i]^S[j]]++;}
  vector<int>D[50];for(int d=1;d<1024;d++)if(R[d]==1)for(U x=ep[d];x;x&=x-1)D[__builtin_ctzll(x)].push_back(d);
  int gain[1024]={},base=0;for(int i=0;i<50;i++){if(D[i].empty()){base++;continue;}
   Bits b=candidate;
   for(int d:D[i]){Bits z=oldhit[d];for(int x:S)z.set(x^d);b&=z;if(b.none())break;}
   for(int p=b._Find_first();p<1024;p=b._Find_next(p))gain[p]++;
  }
  for(int p=candidate._Find_first();p<1024;p=candidate._Find_next(p))if(base+gain[p]<maxk)candidate.reset(p);
 }
 finishafter+=candidate.count();
 for(int p=candidate._Find_first();p<1024;p=candidate._Find_next(p)){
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
int main(int argc,char**argv){maxk=atoi(argv[1]);int limit=atoi(argv[2]);id=0;while(id<limit&&cin>>A[0]){
 for(int i=1;i<50;i++)cin>>A[i];id++;fill(r,r+1024,0);fill(inA,inA+1024,false);fill(endpoints,endpoints+1024,0);for(int i=0;i<50;i++){inA[A[i]]=true;for(int j=0;j<i;j++){int d=A[i]^A[j];r[d]++;endpoints[d]=(1ULL<<i)|(1ULL<<j);}}
 for(int x:A)assert(inA[tr(x)]);
 fill(h,h+1024,-1);H=0;for(int d=1;d<1024;d++)if(!r[d]){h[d]=H;miss[H++]=d;}
 if(H>20||h[512]<0){cerr<<"unsupported holes\n";continue;}full=(1<<H)-1;C.clear();for(int p=0;p<1024;p++)if(!inA[p]){C.push_back(p);int m=0;for(int x:A)m|=bit(p^x);maskv[p]=m;}
 for(int d=1;d<1024;d++){oldhit[d].reset();for(int a:A)oldhit[d].set(a^d);}finishcalls=finishbefore=finishafter=0;fill(vis,vis+1024,0);fill(branches,branches+6,0);tests=protpass=0;bestremaining=0;endsets.clear();vector<int>S;found=rec(S,full,maxk);
 cerr<<"id "<<id<<" holes "<<H<<" calls ";for(int j=0;j<=maxk;j++)cerr<<branches[j]<<",";cerr<<" finishcalls "<<finishcalls<<" before "<<finishbefore<<" after "<<finishafter<<" fullcover "<<tests<<" protectedpass "<<protpass<<" maxremovable "<<bestremaining<<" found "<<found<<endl;if(found)return 0;
 }}
