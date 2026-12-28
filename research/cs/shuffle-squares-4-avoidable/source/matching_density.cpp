#include <bits/stdc++.h>
using namespace std;
int N,L[32],R[32],bn=1,bd=1;uint64_t cnt=0;string path,best;
void dfs(int l,int r,int pos){
 if(r==N){
  cnt++; int b=0,d=1;
  for(int i=0;i<N;i++)for(int j=i;j<N && L[j]<R[i];j++){
   int p=j-i+1,q=R[j]-L[i]+1;
   if(p*d>b*q){b=p;d=q;}
   if(b*bd>=bn*d)return;
  }
  if(b*bd<bn*d){int g=gcd(b,d);bn=b/g;bd=d/g;best=path;}return;
 }
 if(l<N){L[l]=pos;path[pos]='U';dfs(l+1,r,pos+1);}
 if(r<l&&(l>r+1||r+1==N)){R[r]=pos;path[pos]='D';dfs(l,r+1,pos+1);}
}
int main(int argc,char**argv){
 for(N=12;N<=atoi(argv[1]);++N){path.assign(N*2,'?');best="";bn=1;bd=1;cnt=0;dfs(0,0,0);cout<<N<<" "<<cnt<<" "<<bn<<"/"<<bd<<" "<<best<<endl;}
}
