#define DFPN_LIBRARY
#include "dfpn_native.cpp"
int main(){
 load("oracle.bin");loadSym();loadUpper();loadBack();loadForward();
 int id,n,k,b;int yes=0,no=0,unknown=0;
 while(cin>>id>>n>>k>>b){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned v;cin>>v;p.a[i]=U(v);}p.transpose();p=p.reduced();
  int lo=known(p),hi=upper(p),sl=staticlb(p);bool hard=lo>b||sl>b;ProjWitness w;
  if(!hard&&hi>b)hard=proj(p,b,maxremove,&w);
  if(!hard&&hi>b){auto masks=tightMasks(p,b);hard=none_of(masks.begin(),masks.end(),[](U v){return v!=0;});}
  int status=hard?-1:hi<=b?1:0;if(status==1)yes++;else if(status==-1)no++;else unknown++;
  cout<<id<<" "<<status<<" "<<lo<<" "<<sl<<" "<<hi<<"\n";
 }
 cerr<<"frontier scan "<<yes<<" known feasible "<<no<<" refuted by local rule "<<unknown<<" unresolved\n";
}
