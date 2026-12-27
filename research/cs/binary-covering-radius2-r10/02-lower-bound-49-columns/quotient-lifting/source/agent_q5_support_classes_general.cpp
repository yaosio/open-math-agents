#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;int R,minr,P[20]={0,1,2,4,8,16},C[32],base[26];set<U> todo;int perm[120][32];int np;
void dfs(int k,int start,U m){if(k==R){for(int g=1;g<32;g++)if(C[g]<minr)return;todo.insert(m);return;}for(int i=start;i<=26-(R-k);i++){int x=base[i];P[k]=x;for(int j=0;j<k;j++)C[x^P[j]]++;dfs(k+1,i+1,m|1u<<x);for(int j=0;j<k;j++)C[x^P[j]]--;}}
int A[20],D[20],B[5];long long erased;void basisdfs(int k,int start,U span){
 if(k==5){
  int X[32]={};for(int i=0;i<5;i++)for(int j=0;j<(1<<i);j++)X[j+(1<<i)]=X[j]^B[i];
  U mask=0;for(int j=0;j<32;j++)if(span>>X[j]&1u){/*span full; ignored*/}
  U data=0;for(int j=0;j<R;j++)data|=1u<<D[j];
  int L[20],l=0;for(int j=0;j<32;j++)if(data>>X[j]&1u)L[l++]=j;assert(l==R);
  for(int p=0;p<np;p++){U m=0;for(int j=0;j<R;j++)m|=1u<<perm[p][L[j]];erased+=todo.erase(m);}
  return;
 }
 for(int i=start;i<=R-(5-k);i++){int x=D[i];if(span>>x&1u)continue;U s=span;for(U z=span;z;z&=z-1)s|=1u<<(__builtin_ctz(z)^x);B[k]=x;basisdfs(k+1,i+1,s);}
}
int main(int argc,char**argv){R=atoi(argv[1]);minr=(argc>2?atoi(argv[2]):2);int b=0;for(int x=1;x<32;x++)if(x&(x-1))base[b++]=x;assert(b==26);U m=0;for(int i=0;i<6;i++){m|=1u<<P[i];for(int j=0;j<i;j++)C[P[i]^P[j]]++;}dfs(6,0,m);
 int pp[5]={0,1,2,3,4};do{for(int x=0;x<32;x++){int y=0;for(int i=0;i<5;i++)if(x>>i&1)y|=1<<pp[i];perm[np][x]=y;}np++;}while(next_permutation(pp,pp+5));assert(np==120);
 auto t=chrono::steady_clock::now();cout<<"normalized "<<todo.size()<<endl;int cls=0;
 while(!todo.empty()){
  U m=*todo.begin();int i=0;for(U z=m;z;z&=z-1)A[i++]=__builtin_ctz(z);assert(i==R);
  erased=0;for(int j=0;j<R;j++){for(int i=0;i<R;i++)D[i]=A[i]^A[j];basisdfs(0,0,1);}
  assert(erased>0);cout<<"rep "<<++cls<<" orbit "<<erased<<" support ";for(int i=0;i<R;i++)cout<<A[i]<<",";cout<<" remaining "<<todo.size()<<" secs "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }
}
