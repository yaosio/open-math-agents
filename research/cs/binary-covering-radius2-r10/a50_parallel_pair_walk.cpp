#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using B=array<U,16>;
int A[50],C[1024];bool used[1024];B D[1024],holes;int cur;mt19937_64 rng(20261227);
inline void markbit(B&m,int d){m[d>>6]|=1ULL<<(d&63);}
inline bool bit(const B&m,int d){return m[d>>6]>>(d&63)&1;}
inline void clr(B&m,int d){m[d>>6]&=~(1ULL<<(d&63));}
void setup(){memset(C,0,sizeof(C));memset(used,0,sizeof(used));for(int i=0;i<50;i++){used[A[i]]=true;for(int j=0;j<i;j++)C[A[i]^A[j]]++;}holes={};cur=0;for(int d=1;d<1024;d++)if(!C[d]){markbit(holes,d);cur++;}
 for(int p=0;p<1024;p++){D[p]={};for(int x:A)markbit(D[p],p^x);}
}
struct Move{int i,j,d,s;};
int tabu[50][1024];long long tested=0;
Move bestmove(int t,int best,int h){
 Move m{-1,-1,-1,9999};int eq=0;
 for(int i=0;i<50;i++)for(int j=0;j<i;j++){
 int a=A[i],b=A[j];B H=holes;int base=cur;
 for(int k=0;k<50;k++)if(k!=i&&k!=j){int g=a^A[k],l=b^A[k];if(--C[g]==0){markbit(H,g);base++;}if(--C[l]==0){markbit(H,l);base++;}}
 bool ds[1024]={};for(int k=0;k<50;k++)if(k!=i&&k!=j)for(int d:{a^A[k]^h,b^A[k]^h}){
 if(ds[d])continue;ds[d]=true;int p=a^d,q=b^d;if(!d||d==(a^b)||used[p]||used[q])continue;
 tested++;int gain=0;for(int z=0;z<16;z++)gain+=__builtin_popcountll(H[z]&(D[p][z]|D[q][z]));
 int s=base-gain+bit(H,d)+bit(H,d^a^b);
 if((tabu[i][p]>t||tabu[j][q]>t)&&s>=best)continue;
 if(s<m.s){m={i,j,d,s};eq=1;}else if(s==m.s&&rng()%++eq==0)m={i,j,d,s};
 }
 for(int k=0;k<50;k++)if(k!=i&&k!=j){C[a^A[k]]++;C[b^A[k]]++;}
 }
 return m;
}
int main(int argc,char**argv){int steps=atoi(argv[1]),trials=atoi(argv[2]),id=0,global=999;while(cin>>A[0]){for(int i=1;i<50;i++)cin>>A[i];int start[50];copy(A,A+50,start);
 for(int trial=0;trial<trials;trial++){copy(start,start+50,A);setup();int best=cur,last=0,B[50];copy(A,A+50,B);memset(tabu,0,sizeof(tabu));tested=0;
 for(int t=1;t<=steps;t++){
 if(cur<global){global=cur;cout<<"BEST "<<global<<" seed "<<id<<" trial "<<trial<<" ";for(int x:A)cout<<x<<",";cout<<endl;}if(!cur)return 0;
 if(cur<best){best=cur;last=t;copy(A,A+50,B);}
 int h=0,n=0;for(int d=1;d<1024;d++)if(!C[d]&&rng()%++n==0)h=d;
 auto m=bestmove(t,best,h);
 if(m.i<0){cerr<<"empty";break;}int a=A[m.i],b=A[m.j];A[m.i]^=m.d;A[m.j]^=m.d;setup();assert(cur==m.s);tabu[m.i][a]=t+3+rng()%10;tabu[m.j][b]=t+3+rng()%10;
 if(t-last>100){copy(B,B+50,A);setup();for(int j=0;j<2;j++){int i,k,d;do{i=rng()%50;k=rng()%50;d=1+rng()%1023;}while(i==k||used[A[i]^d]||used[A[k]^d]);A[i]^=d;A[k]^=d;setup();}memset(tabu,0,sizeof(tabu));last=t;}
 }
 cerr<<"seed "<<id<<" trial "<<trial<<" best "<<best<<" tested "<<tested<<endl;cout<<"RESULT "<<best<<" seed "<<id<<" trial "<<trial<<" ";for(int x:B)cout<<x<<",";cout<<endl;
 }id++;}
}
