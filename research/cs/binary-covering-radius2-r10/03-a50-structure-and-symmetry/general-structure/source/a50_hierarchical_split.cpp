#include<bits/stdc++.h>
using namespace std;
int P[50],A[50],C[1024],W[512],q,M,need,def,wa,ex,cur;mt19937_64 rng(20261227);
int dh(int d,int n){return max(0,need-(d==0)-n);}
int xp(int d,int n){return max(0,n-(need+1-(d==0)));}
int wp(int w){return max(0,abs(w)-18)/2;}
void setup(){fill(C,C+2*M,0);fill(W,W+M,0);for(int i=0;i<50;i++)for(int j=0;j<i;j++)C[A[i]^A[j]]++;for(int u=0;u<M;u++)for(int x:A)W[u]+=((__builtin_parity(u&(x&(M-1))))^(x>>q))?-1:1;
 def=wa=ex=0;for(int d=0;d<2*M;d++){def+=dh(d,C[d]);ex+=xp(d,C[d]);}for(int u=0;u<M;u++)wa+=wp(W[u]);cur=def*8+wa*8+ex/8;}
int flip(int i,bool commit){int a=A[i],p=a^M,dd=0,ww=0,ee=0;for(int j=0;j<50;j++)if(i!=j){int d=a^A[j],e=p^A[j];dd+=dh(d,C[d]-1)-dh(d,C[d]);ee+=xp(d,C[d]-1)-xp(d,C[d]);C[d]--;dd+=dh(e,C[e]+1)-dh(e,C[e]);ee+=xp(e,C[e]+1)-xp(e,C[e]);C[e]++;}
 for(int u=0;u<M;u++){int z=((__builtin_parity(u&(a&(M-1))))^(a>>q))?2:-2;ww+=wp(W[u]+z)-wp(W[u]);if(commit)W[u]+=z;}
 int delta=8*dd+8*ww+(ex+ee)/8-ex/8;if(commit){A[i]=p;def+=dd;wa+=ww;ex+=ee;cur+=delta;}else for(int j=0;j<50;j++)if(i!=j){C[a^A[j]]++;C[p^A[j]]--;}
 return delta;}
bool stage(int dim,int steps,int attempts){q=dim;M=1<<q;need=1<<(9-q);int best=99999,tabu[50],bestA[50];for(int t=0;t<attempts;t++){
 for(int i=0;i<50;i++)A[i]=P[i]|((rng()&1)<<q);setup();fill(tabu,tabu+50,0);int last=0,trialbest=cur;int B[50];copy(A,A+50,B);
 for(int j=0;j<steps;j++){
  if(!def&&!wa){copy(A,A+50,P);return true;}
  if(cur<trialbest){trialbest=cur;copy(A,A+50,B);last=j;}
  if(cur<best){best=cur;copy(A,A+50,bestA);}
  if(j-last>120){copy(B,B+50,A);setup();for(int l=0;l<3;l++)flip(rng()%50,true);fill(tabu,tabu+50,0);last=j;}
  int d=-1,n=0;for(int v=0;v<2*M;v++)if(dh(v,C[v])&&rng()%++n==0)d=v;
  bool eligible[50]={};if(d>=0){for(int a=0;a<50;a++)for(int b=0;b<a;b++)if((A[a]^A[b])==(d^M))eligible[a]=eligible[b]=true;}else fill(eligible,eligible+50,true);
  int bi=-1,bv=999,eq=0;for(int i=0;i<50;i++)if(eligible[i]){
   int v=flip(i,false);if(tabu[i]>j&&cur+v>=trialbest)continue;if(v<bv){bv=v;bi=i;eq=1;}else if(v==bv&&rng()%++eq==0)bi=i;
  }if(bi<0)bi=rng()%50;flip(bi,true);tabu[bi]=j+3+rng()%7;
 }
 }
 copy(bestA,bestA+50,A);setup();return false;}
int main(int argc,char**argv){int trials=atoi(argv[1]),steps=atoi(argv[2]),attempts=atoi(argv[3]);int hit[10]={},best[10];fill(best,best+10,9999);
 for(int t=0;t<trials;t++){
  int i=0;for(int v=0;v<8;v++)for(int n=0;n<6+(v<2);n++)P[i++]=v;
  for(int d=3;d<10;d++){if(!stage(d,steps,attempts)){if(def<best[d]){best[d]=def;cerr<<"stage "<<d+1<<" near deficit "<<def<<" walsh "<<wa<<" trial "<<t<<endl;}if(d>=7&&def<=4&&wa==0){cout<<"NEAR "<<d+1<<" score "<<def<<" ";for(int p:A)cout<<p<<",";cout<<endl;}break;}hit[d]++;
   if(d>=6){cout<<"LIFT "<<d+1<<" score 0 ";for(int p:P)cout<<p<<",";cout<<endl;}
   if(d==9){for(int p:P)cerr<<p<<" ";cerr<<endl;return 0;}
  }
 }
 for(int d=3;d<10;d++)cerr<<"stage "<<d+1<<" valid "<<hit[d]<<" best failed "<<best[d]<<endl;
}
