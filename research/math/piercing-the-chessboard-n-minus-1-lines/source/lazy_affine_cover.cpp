// Exact open-cell cover SAT formulation; lazy four-sample straightness clauses.
// Usage n number-horizontal-lines [time-limit-seconds]. Total lines n-2.
// Requires CaDiCaL 2.1.2 (source/src/cadical.hpp and libcadical.a).
#include "cadical.hpp"
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using namespace CaDiCaL;
struct Bound { int p,q; int i=-1,j=-1; };
bool lessb(Bound a,Bound b){return (long long)a.p*b.q<(long long)b.p*a.q;}
struct Limit:Terminator {
 chrono::steady_clock::time_point end;
 bool terminate() override {return chrono::steady_clock::now()>end;}
};
int main(int argc,char**argv){
 if(argc<3)return 2;
 int n=atoi(argv[1]),h=atoi(argv[2]),m=n-2,T=n+2;
 if(n<3||h<0||h>m)return 2;
 Solver solver;
 int V=0; long long C=0;
 auto var=[&](){return ++V;};
 auto clause=[&](vector<int> xs){for(int x:xs)solver.add(x);solver.add(0);++C;};
 // index k=0 means floor -1; index n+1 means floor n.
 vector f(m,vector(n+1,vector<int>(T)));
 vector<int> sign(m);
 for(int l=0;l<m;l++){
  sign[l]=var();
  for(int i=0;i<=n;i++){
   for(int k=0;k<T;k++)f[l][i][k]=var();
   clause(f[l][i]);
   for(int k=0;k<T;k++)for(int j=k+1;j<T;j++)clause({-f[l][i][k],-f[l][i][j]});
  }
  for(int i=0;i<n;i++)for(int k=0;k<T;k++){
   for(int j=0;j<T;j++){
    if(abs(j-k)>1)clause({-f[l][i][k],-f[l][i+1][j]});
    if(j==k+1)clause({-f[l][i][k],-f[l][i+1][j],sign[l]});
    if(j==k-1)clause({-f[l][i][k],-f[l][i+1][j],-sign[l]});
   }
  }
  // For straightness on each set of four steps, ++-- and --++ (binary
  // increments 1100/0011) are impossible even in the relaxed path.
  for(int i=0;i+4<=n;i++)for(int k=1;k<=n;k++){
   // positive: first two step heights differ by 2, next by 0 or vice versa.
   if(k+2<=n){
    clause({-f[l][i][k],-f[l][i+2][k+2],-f[l][i+4][k+2]});
    clause({-f[l][i][k],-f[l][i+2][k],-f[l][i+4][k+2]});
   }
   if(k-2>=1){
    clause({-f[l][i][k],-f[l][i+2][k-2],-f[l][i+4][k-2]});
    clause({-f[l][i][k],-f[l][i+2][k],-f[l][i+4][k-2]});
   }
  }
  // Minimal counterexample only: every line intersects the central square.
  vector<int> center;
  for(int i=1;i<n;i++)for(int k=2;k<n;k++)center.push_back(f[l][i][k]);
  clause(center);
 }
 // Cover all cells (transpose x/y for vertical-type lines).
 for(int y=0;y<n;y++)for(int x=0;x<n;x++){
  vector<int> owners;
  for(int l=0;l<m;l++){
   int i=(l<h?x:y),k=(l<h?y:x)+1;
   owners.push_back(f[l][i][k]); owners.push_back(f[l][i+1][k]);
  }
  clause(owners);
 }
 // OPTIONAL hereditary private-cell witnesses: for each line and each
 // of the four (n-1)^2 subboards choose a truly exclusive cell.
 if(argc>4 && atoi(argv[4])>0){
  vector c(m,vector<int>(n*n)),p(m,vector<int>(n*n));
  for(int l=0;l<m;l++)for(int y=0;y<n;y++)for(int x=0;x<n;x++){
   int j=n*y+x, i=(l<h?x:y),k=(l<h?y:x)+1;
   c[l][j]=var();p[l][j]=var();
   clause({-c[l][j],f[l][i][k],f[l][i+1][k]});
   clause({c[l][j],-f[l][i][k]});
   clause({c[l][j],-f[l][i+1][k]});
   clause({-p[l][j],c[l][j]});
  }
  for(int l=0;l<m;l++)for(int j=0;j<n*n;j++)
   for(int l2=0;l2<m;l2++)if(l!=l2)clause({-p[l][j],-c[l2][j]});
  for(int l=0;l<m;l++)for(int dx=0;dx<2;dx++)for(int dy=0;dy<2;dy++){
   vector<int> ps;
   for(int y=dy;y<dy+n-1;y++)for(int x=dx;x<dx+n-1;x++)ps.push_back(p[l][n*y+x]);
   clause(ps);
  }
  // Optional extremal slope-class witness, valid when searching all
  // orientations for a minimal-wrong-class full cover.
  if(atoi(argv[4])>1)for(int l=0;l<m;l++){
   vector<int> witness;
   for(int t=(l<h?0:-(n-1)); t<=(l<h?2*n-4:n-3);t++){
    int w=var();vector<int> low{-w},high{-w};
    for(int y=0;y<n;y++)for(int x=0;x<n;x++){
     int d=(l<h?y+x:y-x);
     if(d<=t)low.push_back(p[l][n*y+x]);
     if(d>=t+2)high.push_back(p[l][n*y+x]);
    }
    clause(low);clause(high);witness.push_back(w);
   }
   // H decreasing is wrong; V increasing is wrong.
   witness.push_back(l<h?sign[l]:-sign[l]);
   clause(witness);
  }
 }
 // Sort lines by starting floor within each orientation group (safe symmetry).
 for(int l=0;l+1<m;l++)if(l+1!=h)
  for(int k=0;k<T;k++)for(int j=0;j<k;j++)
   clause({-f[l][0][k],-f[l+1][0][j]});
 cerr<<"n="<<n<<" h="<<h<<" vars="<<V<<" initial-clauses="<<C<<"\n";
 Limit timer;timer.end=chrono::steady_clock::now()+chrono::seconds(argc>3?atoi(argv[3]):60);
 solver.connect_terminator(&timer);
 vector floors(m,vector<int>(n+1));
 long long iter=0, learned=0;
 while(true){
  int res=solver.solve();
  if(res!=10){cout<<(res==20?"UNSAT": "UNKNOWN")<<" models="<<iter<<" geometry-clauses="<<learned<<"\n";break;}
  ++iter;int bad=0;
  for(int l=0;l<m;l++){
   for(int i=0;i<=n;i++){
    int count=0;
    for(int k=0;k<T;k++)if(solver.val(f[l][i][k])>0){floors[l][i]=k-1;++count;}
    assert(count==1);
   }
  }
  for(int l=0;l<m;l++){
   Bound lo{-1,1},hi{1,1};
   auto &a=floors[l];
   for(int i=0;i<=n;i++)for(int j=i+1;j<=n;j++){
    if(a[j]!=-1&&a[i]!=n){
     Bound b{a[j]-a[i]-1,j-i,i,j};
     if(lessb(lo,b))lo=b;
    }
    if(a[j]!=n&&a[i]!=-1){
     Bound b{a[j]+1-a[i],j-i,i,j};
     if(lessb(b,hi))hi=b;
    }
   }
   if(!lessb(lo,hi)){
    vector<int> ng;
    for(int i:{lo.i,lo.j,hi.i,hi.j})if(i>=0)ng.push_back(-f[l][i][a[i]+1]);
    sort(ng.begin(),ng.end());ng.erase(unique(ng.begin(),ng.end()),ng.end());
    assert(!ng.empty()&&ng.size()<=4);
    clause(ng);++learned;++bad;
   }
  }
  if(!bad){
   cout<<"SAT REALIZABLE models="<<iter<<" geometry-clauses="<<learned<<"\n";
   for(int l=0;l<m;l++){cout<<(l<h?'H':'V');for(int k:floors[l])cout<<' '<<k;cout<<'\n';}
   break;
  }
  if(iter%1000==0)cerr<<"models="<<iter<<" learned="<<learned<<"\n";
 }
 solver.disconnect_terminator();
}
