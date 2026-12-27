#include <iostream>
#include <array>
#include <vector>
#include <chrono>
#include <cstdint>
#include <algorithm>
using namespace std;
constexpr int C=40;
int N,w[C],v[C][C][C],pick[C],num[C];
uint64_t nodes,leaves,good;
int minbest=0,bestholes=10000;
void dfs(int i,int left,int k){
 nodes++;
 if(left==0){
  leaves++;int mm=10000,holes=0;
  for(int j=0;j<N;j++){mm=min(mm,num[j]);if(num[j]<4)holes++;}
  if(mm>minbest|| (mm==minbest&&holes<bestholes)){
   minbest=mm;bestholes=holes;cerr<<"best "<<mm<<" deficient classes "<<holes<<" leaf "<<leaves<<endl;
  }
  if(mm>=4){
   good++;
   cout<<k;for(int j=0;j<k;j++)cout<<" "<<pick[j];cout<<"\n";
  }
  return;
 }
 if(i==N || left<0)return;
 int rem=0;for(int j=i;j<N;j++)rem+=w[j];
 if(rem<left)return;
 for(int a=i;a<N;a++){
  if(w[a]>left)continue;
  // Remaining all weight3 after singleton block.
  if(w[a]==3&&left%3)break;
  for(int j=0;j<N;j++){
   int dd=v[a][a][j];for(int q=0;q<k;q++)dd+=v[a][pick[q]][j];num[j]+=dd;
  }
  pick[k]=a;dfs(a+1,left-w[a],k+1);
  for(int j=0;j<N;j++){
   int dd=v[a][a][j];for(int q=0;q<k;q++)dd+=v[a][pick[q]][j];num[j]-=dd;
  }
 }
}
int main(){
 cin>>N;for(int i=0;i<N;i++)cin>>w[i];
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++)cin>>v[i][j][k];
 auto t=chrono::steady_clock::now();dfs(0,16,0);
 cerr<<"nodes "<<nodes<<" leaves "<<leaves<<" good "<<good<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
