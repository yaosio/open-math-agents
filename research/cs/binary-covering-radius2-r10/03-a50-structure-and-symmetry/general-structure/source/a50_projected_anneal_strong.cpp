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
int main(int argc,char**argv){
 dimen=atoi(argv[1]);M=1<<dimen;need=(1<<(10-dimen))+1;int runs=argc>2?atoi(argv[2]):100,steps=argc>3?atoi(argv[3]):20000;
 int overall=1e9,found=0;
 for(int r=0;r<runs;r++){
  init();best=cur;for(int t=0;t<steps;t++){
   if(cur==0)break;
   int i=6+rng()%44,p=allowed(i),delta=move(i,p,false);
   if(paircost&&rng()%10<9){
    int d=-1,k=0;for(int v=0;v<M;v++)if(pen(v,cnt[v])){k++;if(rng()%k==0)d=v;}
    for(int trial=0;trial<8;trial++){
     int j=rng()%50;int q=A[j]^d;bool side=(q>>5)&1;
     int h=side?19+rng()%31:6+rng()%13;
     if(h==j||(!side&&(q&31)==0)||q==A[h])continue;
     int z=move(h,q,false);if(z<delta){i=h;p=q;delta=z;}
    }
   }
   double temp=0.8*(1.-double(t)/steps)+0.03;
   if(delta<=0||generate_canonical<double,53>(rng)<exp(-delta/temp))move(i,p,true);
   best=min(best,cur);
  }
  if(best<overall){overall=best;cerr<<"run "<<r<<" best "<<best<<" final "<<cur<<" pair "<<paircost<<" walsh "<<wa<<"\n";}
  if(cur==0){cout<<"KEEP ";for(int x:A)cout<<x<<",";cout<<"\n";found++;}
 }
 cerr<<"runs "<<runs<<" found "<<found<<" overall "<<overall<<"\n";
}
