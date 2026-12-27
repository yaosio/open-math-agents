#include<bits/stdc++.h>
using namespace std;
int A[50],cnt[1024],W[1024],dimen,M,need,H[1024],core[6]={0,1,2,4,8,15};
int best,cur,wa,paircost,phase;
mt19937_64 rng(20261227);
int pen(int d,int v){return max(0,(need-(d==0))-v);}
int wpen(int v){return max(0,abs(v)-18)/2;}
int allowed(int i){
 int q;
 if(i<19)q=1+rng()%31;else q=32+rng()%32;
 int high=dimen==6?0:(rng()%(1<<(dimen-6))<<6);
 return q|high;
}
void init(){
 fill(cnt,cnt+M,0);fill(W,W+M,0);
 for(int i=0;i<6;i++)A[i]=(core[i]&((1<<(dimen-6))-1))<<6;
 for(int i=6;i<50;i++)A[i]=allowed(i);
 for(int i=0;i<50;i++)for(int j=0;j<i;j++)cnt[A[i]^A[j]]++;
 for(int u=1;u<M;u++)for(int p:A)W[u]+=__builtin_parity(u&p)?-1:1;
 paircost=wa=0;for(int d=0;d<M;d++)paircost+=pen(d,cnt[d]);for(int u=1;u<M;u++)wa+=wpen(W[u]);cur=paircost+4*wa;
}
int move(int i,int p,bool apply){
 int a=A[i],diff=p^a,delta=0,dw=0;
 if(a==p)return 0;
 // update pair counts exactly, including repeated positions.
 for(int j=0;j<50;j++)if(j!=i){int d=a^A[j],e=p^A[j];delta+=pen(d,cnt[d]-1)-pen(d,cnt[d]);cnt[d]--;delta+=pen(e,cnt[e]+1)-pen(e,cnt[e]);cnt[e]++;}
 for(int u=1;u<M;u++)if(__builtin_parity(u&diff)){
  int z=__builtin_parity(u&a)?2:-2;dw+=wpen(W[u]+z)-wpen(W[u]);if(apply)W[u]+=z;
 }
 if(apply){A[i]=p;paircost+=delta;wa+=dw;cur+=delta+4*dw;}
 else for(int j=0;j<50;j++)if(j!=i){cnt[a^A[j]]++;cnt[p^A[j]]--;}
 return delta+4*dw;
}
void setup(){
 fill(cnt,cnt+M,0);fill(W,W+M,0);
 for(int i=0;i<50;i++)for(int j=0;j<i;j++)cnt[A[i]^A[j]]++;
 for(int u=1;u<M;u++)for(int p:A)W[u]+=__builtin_parity(u&p)?-1:1;
 paircost=wa=0;for(int d=0;d<M;d++)paircost+=pen(d,cnt[d]);for(int u=1;u<M;u++)wa+=wpen(W[u]);cur=paircost+4*wa;
}
int tabu[50][1024],mark[50][1024],bestA[50],stamp=0;
int main(int argc,char**argv){
 dimen=atoi(argv[1]);M=1<<dimen;need=1<<(10-dimen);int steps=argc>2?atoi(argv[2]):1000;
 int id;while(cin>>id){for(int&x:A)cin>>x;setup();int first=cur;best=cur;copy(A,A+50,bestA);fill(&tabu[0][0],&tabu[0][0]+50*1024,0);
 int last=0;
 for(int t=1;t<=steps;t++){
  if(cur==0)break;
  int d=-1,k=0;for(int v=0;v<M;v++)if(pen(v,cnt[v])){k++;if(rng()%k==0)d=v;}
  int bd=INT_MAX,bi=-1,bp=-1,nt=0;stamp++;
  if(d>=0){for(int j=0;j<50;j++){
   int p=A[j]^d;bool side=(p>>5)&1;if(!side&&(p&31)==0)continue;
   for(int i=side?19:6;i<(side?50:19);i++)if(i!=j&&A[i]!=p&&mark[i][p]!=stamp){
    mark[i][p]=stamp;int delta=move(i,p,false);if(tabu[i][p]>t&&cur+delta>=best)continue;
    if(delta<bd){bd=delta;bi=i;bp=p;nt=1;}else if(delta==bd&&rng()%++nt==0){bi=i;bp=p;}
   }
  }}
  if(bi<0){bi=6+rng()%44;bp=allowed(bi);bd=move(bi,bp,false);}
  int old=A[bi];move(bi,bp,true);tabu[bi][old]=t+5+rng()%8;
  if(cur<best){best=cur;copy(A,A+50,bestA);last=t;}
  if(t-last>250){copy(bestA,bestA+50,A);setup();for(int j=0;j<3;j++){int i=6+rng()%44;move(i,allowed(i),true);}last=t;fill(&tabu[0][0],&tabu[0][0]+50*1024,0);}
 }
 cout<<"RESULT "<<id<<" initial "<<first<<" best "<<best<<" ";for(int x:bestA)cout<<x<<",";cout<<endl;
 if(best==0)cerr<<"FOUND "<<id<<endl;
 }
}
