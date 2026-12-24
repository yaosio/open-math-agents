#define main old_fast_main
#include "fast_search.cpp"
#undef main
#include <cmath>
int main(){
 adaptiveIdealMasks=true;
 int id,n,k,b;cout<<"id,n,k,b,static,baseline,predicted,edges\n";
 while(cin>>id>>n>>k>>b){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned v;cin>>v;p.a[i]=U(v);}p.transpose();H c=0,phi=0;int st=staticlb(p,&c,&phi);
  int edges=0,mins=0,maxs=0,maxdeg=0,d2=0;
  for(int i=0;i<p.n;i++){int d=pc(p.a[i]|p.b[i]);maxdeg=max(maxdeg,d);d2+=d*d;edges+=pc(p.a[i]);mins+=!p.b[i];maxs+=!p.a[i];}
  double pred=-0.9458016266+0.0950256255*n+0.1911542083*k+0.3763946691*log2(double(c))+0.6986607373*log2(double(phi))+0.0687486047*st-0.2839529619*double(edges)/n+0.0390851469*mins+0.0563274702*maxs+0.0199588804*maxdeg-0.0407206130*double(d2)/n;
  double base=-1.076454-.081455*n+1.780707*log2(double(c));
  cout<<id<<","<<n<<","<<k<<","<<b<<","<<st<<","<<max(double(st),base)<<","<<max(double(st),pred)<<","<<edges<<"\n";
 }
}
