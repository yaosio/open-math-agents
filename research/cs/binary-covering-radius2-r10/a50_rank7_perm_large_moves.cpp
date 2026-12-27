#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,16>;
int A[50],C[1024],cur;bool used[1024];mt19937 rng(20261227);
inline void mark(M&m,int d){m[d>>6]|=1ULL<<(d&63);}
inline bool get(const M&m,int d){return m[d>>6]>>(d&63)&1;}
void setup(){fill(C,C+1024,0);fill(used,used+1024,false);for(int i=0;i<50;i++){assert(!used[A[i]]);used[A[i]]=true;for(int j=0;j<i;j++)C[A[i]^A[j]]++;}cur=0;for(int d=1;d<1024;d++)cur+=C[d]==0;}
void extras(){int r[1024]={},h[1024];fill(h,h+1024,-1);bool S[1024]={};for(int i=0;i<48;i++){S[A[i]]=true;for(int j=0;j<i;j++)r[A[i]^A[j]]++;}
 int H=0;for(int d=1;d<1024;d++)if(!r[d])h[d]=H++;if(H>64)return;U mask[1024]={},full=H==64?~0ULL:((1ULL<<H)-1);vector<int>L;
 for(int p=512;p<1024;p++)if(!S[p]){L.push_back(p);for(int i=0;i<48;i++)if(h[p^A[i]]>=0)mask[p]|=1ULL<<h[p^A[i]];}
 int best=999,bi=-1,bj=-1,n=0;for(int p:L)for(int q:L)if(q<p){U m=mask[p]|mask[q];if(h[p^q]>=0)m|=1ULL<<h[p^q];int s=__builtin_popcountll(full&~m);if(s<best){best=s;bi=p;bj=q;n=1;}else if(s==best&&rng()%++n==0){bi=p;bj=q;}}
 if(best<=cur){A[48]=bi;A[49]=bj;setup();assert(best==cur);}
}
vector<array<int,8>>perms;
int bestgroup(int g,bool alternate){int lo=16+8*g,hi=lo+8,common=A[lo]&~63;int r[1024]={};vector<int>S;for(int i=0;i<50;i++)if(i<lo||i>=hi)S.push_back(A[i]);for(int i=0;i<42;i++)for(int j=0;j<i;j++)r[S[i]^S[j]]++;
 M H{};int missing=0;for(int d=1;d<1024;d++)if(!r[d]){mark(H,d);missing++;}
 M cover[8][8]{};bool forb[8][8]={};int old[8];for(int i=0;i<8;i++)old[A[lo+i]&7]=(A[lo+i]>>3)&7;
 for(int x=0;x<8;x++)for(int y=0;y<8;y++){int p=common|x|(y<<3);if(find(S.begin(),S.end(),p)!=S.end()){forb[x][y]=true;continue;}for(int s:S)if(!r[p^s])mark(cover[x][y],p^s);}
 int best=999,n=0;array<int,8>B{};bool have=false;
 for(auto &p:perms){bool good=true,same=true;for(int x=0;x<8;x++){if(forb[x][p[x]]){good=false;break;}if(p[x]!=old[x])same=false;}if(!good||(alternate&&same))continue;M m{};for(int x=0;x<8;x++)for(int j=0;j<16;j++)m[j]|=cover[x][p[x]][j];for(int i=0;i<8;i++)for(int j=0;j<i;j++){int d=(i^j)|((p[i]^p[j])<<3);if(!r[d])mark(m,d);}int ncover=0;for(U u:m)ncover+=__builtin_popcountll(u);int s=missing-ncover;
  if(s<best){best=s;B=p;n=1;have=true;}else if(s==best&&rng()%++n==0){B=p;have=true;}
 }
 if(!have)return cur;for(int x=0;x<8;x++)A[lo+x]=common|x|(B[x]<<3);setup();assert(cur==best);return best;
}
void out(const char*tag,int id,int s){cout<<tag<<" "<<s<<" seed "<<id<<" ";for(int p:A)cout<<p<<",";cout<<endl;}
int main(int argc,char**argv){int steps=atoi(argv[1]),limit=atoi(argv[2]),id=0,global=999;array<int,8>p{0,1,2,3,4,5,6,7};do perms.push_back(p);while(next_permutation(p.begin(),p.end()));
 while(id<limit&&cin>>A[0]){for(int i=1;i<50;i++)cin>>A[i];setup();extras();int best=cur,B[50];copy(A,A+50,B);
 for(int j=0;j<steps;j++){if(cur<global){global=cur;out("BEST",id,cur);cerr<<"best "<<cur<<" id "<<id<<" step "<<j<<endl;}if(!cur)return 0;if(cur<best){best=cur;copy(A,A+50,B);}
 int g=rng()%4;bestgroup(g,j%3==0);extras();
 if(j%20==19&&cur>best+5){copy(B,B+50,A);setup();}
 }copy(B,B+50,A);setup();out("RESULT",id++,cur);
 }}
