#include <bits/stdc++.h>
using namespace std;int cls[5][64],used[5][8],ex[5],target=10;int T[12];uint64_t H,mask[12];uint64_t nodes[12]={};auto start=chrono::steady_clock::now();
bool dfs(int k,int x0,uint64_t C){
 ++nodes[k];if(k==target){if((C&H)==H){cout<<"FOUND ";for(int i=0;i<k;i++)cout<<T[i]<<" ";cout<<endl;return true;}return false;}
 int left=target-k;
 if(__builtin_popcountll(H&~C)>left*(left-1)/2+left*k)return false;
 // At most two duplicate quotient classes per original direction.
 for(int i=0;i<5;i++)if(ex[i]>target-8)return false;
 for(int x=x0;x<=64-left;x++){
  bool ok=true;for(int i=0;i<5;i++)if(used[i][cls[i][x]]&&ex[i]==target-8){ok=false;break;}
  if(!ok)continue;uint64_t c=C;for(int j=0;j<k;j++)c|=1ULL<<(x^T[j]);
  T[k]=x;for(int i=0;i<5;i++){int a=cls[i][x];if(used[i][a]++)++ex[i];}
  if(dfs(k+1,x+1,c))return true;
  for(int i=0;i<5;i++){int a=cls[i][x];if(--used[i][a])--ex[i];}
 }
 return false;
}
int main(int argc,char**argv){if(argc>1)target=atoi(argv[1]);for(int i=0;i<5;i++){int U[8];for(int&x:U)cin>>x;fill(cls[i],cls[i]+64,-1);int k=0;for(int x=0;x<64;x++)if(cls[i][x]<0){for(int u:U)cls[i][x^u]=k;k++;}assert(k==8);used[i][cls[i][0]]=1;}int h;while(cin>>h)H|=1ULL<<h;bool ok=dfs(1,1,0);cout<<"done "<<ok<<" nodes ";for(int i=1;i<=target;i++)cout<<nodes[i]<<",";cout<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
