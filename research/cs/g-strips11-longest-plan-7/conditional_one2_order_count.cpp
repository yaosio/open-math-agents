// Static causal-order upper bound diagnostics for exactly one two-literal
// conditional SCC (distinct variables); all other SCCs singletons.
// Each SCC order represented by one adjacent block of size two, up to
// internal swap and variable signed relabeling.
#include<bits/stdc++.h>
using namespace std;int mate[14],v[14],sg[14];long long types=0,termcount=0,coarse=0,dualcut=0,remaining=0,shapes=0;int maximum=0;long long pairings=0;
int dual(int block,int term){
 int lam[7]{};for(int i:{block,block+1})lam[v[i]]=(term>>i&1)?4:-4; // cyclic vertex weights 0
 int d[14]{},out=0;
 for(int i=0;i<14;i++){
  int best=0;for(int j=0;j<i;j++)if(j!=mate[i])best=max(best,d[j]);
  int w=4+((term>>i&1)?-lam[v[i]]:lam[v[i]]);d[i]=best+w;
  if(i==block+1){d[i]=d[block]=max(d[i],d[block]);}
 }
 for(int i=0;i<14;i++)if(term>>i&1)out+=d[i];
 for(int i=0;i<7;i++)out+=max(0,lam[i]);return out/4;
}
void run(){
 pairings++;
 for(int b=0;b<13;b++)if(mate[b]!=b+1){
  int q[14];auto swap=[&](int x){return x==b?b+1:x==b+1?b:x;};for(int i=0;i<14;i++)q[swap(i)]=swap(mate[i]);if(lexicographical_compare(q,q+14,mate,mate+14))continue;
  types++;bool any=false;
  for(int z=0;z<128;z++){int term=0,C[14],s=0;for(int i=13;i>=0;i--){bool t=sg[i]==(z>>v[i]&1);term|=int(t)<<i;s+=t;C[i]=s;}C[b]=C[b+1]=100;
   int cap=0;for(int i=0;i<14;i++)if(i<mate[i]){int j=mate[i],a=min(C[i],C[j]+(term>>i&1)),c=min(C[j],C[i]+(term>>j&1)),u=a+c;
    if(j==i+1&&i!=b-1&&i!=b&&i!=b+1)u=min(u,C[i]);cap+=u;}
   termcount++;if(cap<51){coarse++;continue;}int w=dual(b,term);if(w<51){dualcut++;continue;}remaining++;any=true;maximum=max(maximum,min(cap,w));
  }shapes+=any;
 }
}
void rec(int used,int n){if(n==7){run();return;}int a=0;while(used>>a&1)a++;for(int b=a+1;b<14;b++)if(!(used>>b&1)){mate[a]=b;mate[b]=a;v[a]=v[b]=n;sg[a]=0;sg[b]=1;rec(used|1<<a|1<<b,n+1);}}
int main(){auto t=chrono::steady_clock::now();rec(0,0);cout<<"pairings "<<pairings<<" SCC order shapes "<<types<<" term assignments "<<termcount<<" coarse "<<coarse<<" dual "<<dualcut<<" remaining "<<remaining<<" shapes "<<shapes<<" maximum relaxed "<<maximum<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
