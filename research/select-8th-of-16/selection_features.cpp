#define main old_fast_main
#include "fast_search.cpp"
#undef main
#include <cmath>
int main(){
 load("oracle.bin");
 cout<<"n,k,logc,logphi,static,edges,mins,maxs,maxdeg,degree2,exact\n";
 for(auto&r:oracle){
  if(r.n<7||r.k<3||r.v==0)continue;
  if(r.h%(r.n==12?47:r.n==11?7:1))continue;
  P p;p.n=r.n;p.k=r.k;copy(r.a.begin(),r.a.end(),p.a.begin());p.transpose();
  H c=0,phi=0;int lo=staticlb(p,&c,&phi);
  int edges=0,mins=0,maxs=0,maxdeg=0,d2=0;
  for(int i=0;i<p.n;i++){int d=pc(p.a[i]|p.b[i]);maxdeg=max(maxdeg,d);d2+=d*d;edges+=pc(p.a[i]);mins+=!p.b[i];maxs+=!p.a[i];}
  cout<<p.n<<","<<p.k<<","<<log2(double(c))<<","<<log2(double(phi))<<","<<lo<<","<<edges<<","<<mins<<","<<maxs<<","<<maxdeg<<","<<d2<<","<<int(r.v)<<"\n";
 }
}
