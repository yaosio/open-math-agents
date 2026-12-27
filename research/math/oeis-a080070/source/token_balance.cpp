#include <iostream>
#include <vector>
#include <cassert>
#include <unordered_map>
#include <algorithm>
using namespace std;
struct State {
 vector<int>p,c,ep,ec;
 int r=0;
 State(int n):p(n+1),c(n+1),ep(n+1),ec(n+1){}
 int M(int x,int u,int e){
  if(!x)return u;
  int a=p[x],b=c[x],ea=ep[x],eb=ec[x];
  p[x]=u;ep[x]=e;
  c[x]=M(a,0,0);ec[x]=ea;
  return M(b,x,eb);
 }
 bool step(int n){r=M(r,n,n);return c[r]==0;}
};

int main(int argc,char**argv){
 int N=atoi(argv[1]);State s(N);vector<int>bal(N+1),lo(N+1);int neg=0,maxneg=0;int M=0,U=0;
 for(int n=1;n<=N;n++){
  int prev=s.r,e=0;
  while(prev&&s.c[prev]){e=s.ec[prev];prev=s.c[prev];}
  bool hit=s.step(n);
  if(e){
   if(hit)M++,bal[e]--;else U++,bal[e]++;
   lo[e]=min(lo[e],bal[e]);if(bal[e]<0)maxneg=max(maxneg,-bal[e]);
  }
 }
 for(int i=1;i<=N;i++)neg+=bal[i]<0;
 cout<<"marked "<<M<<" unmarked "<<U<<" negative tokens "<<neg<<" max debt "<<maxneg<<" total debt ";
 int debt=0;for(int v:bal)debt+=max(0,-v);cout<<debt<<"\n";
}
