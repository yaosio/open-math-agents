// Exact last-root pointer recurrence for A080070. No persistent allocation per step.
// p[x] = prior root, c[x] = final child. 0=empty. root r points to final root.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Direct {
 vector<int> p,c;int r=0;
 Direct(int N):p(N+1),c(N+1){}
 int M(int x,int u){
  if(!x)return u;
  int a=p[x],b=c[x];p[x]=u;c[x]=M(a,0);return M(b,x);
 }
 bool step(int n){r=M(r,n);return !c[r];}
};
struct Paths {
 vector<int> p,c,pp,cc,tip;int r=0;
 Paths(int N):p(N+1),c(N+1),pp(N+1),cc(N+1),tip(N+1){}
 bool step(int n){
  if(n==1){r=1;return true;}
  // Reverse the old child paths. The added edge connects the old root to the fresh leaf.
  fill(pp.begin()+1,pp.begin()+n+1,0);
  for(int i=1;i<n;i++)if(c[i])pp[c[i]]=i;
  assert(pp[r]==0);pp[r]=n;
  // Each child graph is a disjoint union of paths. Assign each vertex its path endpoint.
  for(int i=1;i<n;i++)if(!c[i]){
   int j=i;while(j!=n&&j){tip[j]=i;j=pp[j];}
  }
  // Every prior-sibling edge is redirected to the endpoint of its old child path.
  for(int i=1;i<n;i++)cc[i]=p[i]?tip[p[i]]:0;
  cc[n]=0;int rr=tip[r];
  p.swap(pp);c.swap(cc);r=rr;
  return !c[r];
 }
};

// Only chain heads need tips. Store inverse p, and both directions of c.
// Every old child path contributes one new child edge, except the root path.
struct Compact {
 vector<int> ip,c,ic,cc,iic;int r=0;
 Compact(int N):ip(N+1),c(N+1),ic(N+1),cc(N+1),iic(N+1){}
 bool step(int n){
  if(n==1){r=1;return true;}
  fill(cc.begin()+1,cc.begin()+n+1,0);fill(iic.begin()+1,iic.begin()+n+1,0);
  int rr=0;
  for(int i=1;i<n;i++)if(!c[i]){
   int j=i;while(ic[j])j=ic[j];
   if(j==r){rr=i;assert(!ip[j]);}
   else {int src=ip[j];assert(src);cc[src]=i;iic[i]=src;}
  }
  assert(rr);
  // inverse of new p is old c, plus the fresh leaf pointing to old root.
  c[n]=r;ip.swap(c);c.swap(cc);ic.swap(iic);r=rr;
  return !c[r];
 }
};
int main(int argc,char**argv){
 if(argc<3)return 2;int N=atoi(argv[1]),mode=atoi(argv[2]);Direct d(N);Paths p(N);Compact z(N);
 int m=0,worst=1e9;uint64_t h=0;auto start=chrono::steady_clock::now();
 for(int n=1;n<=N;n++){
  bool a=mode==3?z.step(n):mode==1?p.step(n):d.step(n);
  if(mode==2){bool h=z.step(n);assert(h==a&&z.r==d.r);for(int i=1;i<=n;i++){assert(d.c[i]==z.c[i]);if(d.p[i])assert(z.ip[d.p[i]]==i);if(d.c[i])assert(z.ic[d.c[i]]==i);}bool b=p.step(n);assert(a==b&&d.r==p.r);for(int i=1;i<=n;i++)assert(d.p[i]==p.p[i]&&d.c[i]==p.c[i]);}
  if(a)m++,h=h*1000003+n;if(n>=18)worst=min(worst,n-3*m);
 }
 cout<<"N "<<N<<" mode "<<mode<<" marks "<<m<<" minslack "<<worst<<" hash "<<h<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
