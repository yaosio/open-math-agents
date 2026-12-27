#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int A[50],C[1024],cur,tabu[50][1024];bool used[1024];mt19937 rng(20261227);
int mul(int a,int b){int z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&8)a^=11;}return z;}
void setup(){fill(C,C+1024,0);fill(used,used+1024,false);for(int i=0;i<50;i++){assert(!used[A[i]]);used[A[i]]=true;for(int j=0;j<i;j++)C[A[i]^A[j]]++;}cur=0;for(int d=1;d<1024;d++)cur+=C[d]==0;}
int upd(int d,int delta){int old=C[d];C[d]+=delta;return (C[d]==0)-(old==0);}
int swapval(int i,int j,bool commit){int a=A[i],b=A[j],d=(a^b)&56,p=a^d,q=b^d;if(!d)return 0;int delta=0;
 for(int k=0;k<50;k++)if(k!=i&&k!=j){delta+=upd(a^A[k],-1);delta+=upd(b^A[k],-1);delta+=upd(p^A[k],1);delta+=upd(q^A[k],1);}
 if(commit){used[a]=used[b]=false;used[p]=used[q]=true;A[i]=p;A[j]=q;cur+=delta;}
 else for(int k=0;k<50;k++)if(k!=i&&k!=j){upd(a^A[k],1);upd(b^A[k],1);upd(p^A[k],-1);upd(q^A[k],-1);}
 return delta;
}
int mv(int i,int p,bool commit){int a=A[i];if(a==p)return 0;int delta=0;for(int j=0;j<50;j++)if(j!=i){delta+=upd(a^A[j],-1);delta+=upd(p^A[j],1);}if(commit){used[a]=false;used[p]=true;A[i]=p;cur+=delta;}else for(int j=0;j<50;j++)if(j!=i){upd(a^A[j],1);upd(p^A[j],-1);}return delta;}
void optimize_extras(){
 // Optimize both extras exactly for the fixed base48, using mask over missing syndromes.
 int r[1024]={},h[1024];fill(h,h+1024,-1);bool S[1024]={};for(int i=0;i<48;i++){S[A[i]]=true;for(int j=0;j<i;j++)r[A[i]^A[j]]++;}
 int H=0;for(int d=1;d<1024;d++)if(!r[d])h[d]=H++;if(H>64)return;
 U mask[1024]={},full=H==64?~0ULL:((1ULL<<H)-1);vector<int>L;for(int p=512;p<1024;p++)if(!S[p]){L.push_back(p);for(int i=0;i<48;i++)if(h[p^A[i]]>=0)mask[p]|=1ULL<<h[p^A[i]];}
 int best=999,bi=-1,bj=-1;for(int p:L)for(int q:L)if(q<p){U m=mask[p]|mask[q];if(h[p^q]>=0)m|=1ULL<<h[p^q];int s=__builtin_popcountll(full&~m);if(s<best){best=s;bi=p;bj=q;}}
 if(best<=cur){A[48]=bi;A[49]=bj;setup();assert(best==cur);}
}
void report(const char*tag,int score,int id){cout<<tag<<" "<<score<<" trial "<<id<<" ";for(int x:A)cout<<x<<",";cout<<endl;}
int main(int argc,char**argv){int trials=atoi(argv[1]),steps=atoi(argv[2]),global=999;
 for(int r=0;r<trials;r++){
 for(int i=0;i<8;i++){A[i]=i;A[8+i]=64|(i<<3);}vector<int>m{1,2,3,4,5,6,7};shuffle(m.begin(),m.end(),rng);
 for(int z=0;z<4;z++){vector<int>P(8);for(int x=0;x<8;x++)P[x]=mul(x,m[z]);if(r%3==1)for(int j=0;j<2;j++)swap(P[rng()%8],P[rng()%8]);if(r%3==2)shuffle(P.begin(),P.end(),rng);
 for(int x=0;x<8;x++)A[16+z*8+x]=512|(z<<7)|((z==0)<<6)|x|(P[x]<<3);}
 for(int i=48;i<50;i++){int p;do p=512+rng()%512;while(find(A,A+i,p)!=A+i);A[i]=p;}setup();optimize_extras();int best=cur,last=0,B[50];copy(A,A+50,B);memset(tabu,0,sizeof(tabu));
 for(int t=1;t<=steps;t++){
  if(cur<global){global=cur;report("BEST",global,r);cerr<<"best "<<global<<" trial "<<r<<" step "<<t<<endl;}if(!cur)return 0;if(cur<best){best=cur;last=t;copy(A,A+50,B);}
  if(t-last>150){copy(B,B+50,A);setup();for(int k=0;k<2;k++){int z=rng()%4,i=16+z*8+rng()%8,j=16+z*8+rng()%8;if(i!=j){int d=(A[i]^A[j])&56;if(!used[A[i]^d]&&!used[A[j]^d])swapval(i,j,true);}}optimize_extras();memset(tabu,0,sizeof(tabu));last=t;}
  int bi=-1,bj=-1,bv=999,kind=0,eq=0;
  for(int z=0;z<4;z++)for(int i=16+z*8;i<24+z*8;i++)for(int j=16+z*8;j<i;j++){int d=(A[i]^A[j])&56,p=A[i]^d,q=A[j]^d;if(!d||used[p]||used[q])continue;int v=swapval(i,j,false);if((tabu[i][p]>t||tabu[j][q]>t)&&cur+v>=best)continue;if(v<bv){bv=v;bi=i;bj=j;kind=0;eq=1;}else if(v==bv&&rng()%++eq==0){bi=i;bj=j;kind=0;}}
  for(int i=48;i<50;i++)for(int p=512;p<1024;p++)if(!used[p]){int v=mv(i,p,false);if(tabu[i][p]>t&&cur+v>=best)continue;if(v<bv){bv=v;bi=i;bj=p;kind=1;eq=1;}else if(v==bv&&rng()%++eq==0){bi=i;bj=p;kind=1;}}
  if(bi<0)break;int a=A[bi];if(kind){mv(bi,bj,true);tabu[bi][a]=t+4+rng()%9;}else{int b=A[bj];swapval(bi,bj,true);tabu[bi][a]=t+4+rng()%9;tabu[bj][b]=t+4+rng()%9;}
  if(t%40==0)optimize_extras();
 }
 copy(B,B+50,A);setup();report("RESULT",best,r);
 }}
