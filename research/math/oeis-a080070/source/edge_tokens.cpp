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
 int N=atoi(argv[1]);State s(N);vector<bool>mark(N+1);vector<int>hit(N+1),hitsfirst(N+1);
 int tot=0,repeated=0,birthAfterMark=0;for(int n=1;n<=N;n++){
  mark[n]=s.step(n);if(!mark[n]||n==1)continue;tot++;
  int e=s.ep[s.r];assert(e>=2);
  if(hit[e]++)repeated++;else hitsfirst[e]=n;
  if(mark[e-1])birthAfterMark++;
  if(n<50)cout<<"mark "<<n<<" root "<<s.r<<" token "<<e<<" hit "<<hit[e]<<" birthAfterMark "<<mark[e-1]<<"\n";
 }
 cout<<"total "<<tot<<" repeated "<<repeated<<" birthAfterMark "<<birthAfterMark<<" distinct "<<tot-repeated<<" max "<<*max_element(hit.begin(),hit.end())<<"\n";
}
