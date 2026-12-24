#define DFPN_LIBRARY
#include "dfpn_proved.cpp"
int main(int argc,char**argv){
 load("oracle.bin");loadSym();loadUpper();loadBack();loadForwardFile("proved-median.bin",false);loadForwardFile("root-strata-forward.bin",false);loadForwardFile("root-second-forward.bin",false); // independently verified unconditional claims
 const char*out=argc>1?argv[1]:"stratified-proof.json";
 reuseHash=true;adaptiveIdealMasks=true;compactSolved=true;orbitPrune=true;usetight=true;usemodel=true;
 poolLimit=2000000; // shared across a small batch
 int id,n,k,v,done=0,ok=0;vector<Node*>roots;vector<int>ids;auto start=chrono::steady_clock::now();int targetSize=-1;
 while(cin>>id>>n>>k>>v){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned x;cin>>x;p.a[i]=U(x);}p.transpose();
  if(targetSize<0){targetSize=n;maxKnownN=n-1;}assert(n==targetSize);
  abortSearch=false;deadline=chrono::steady_clock::now()+chrono::seconds(3);
  Node*r=getNode(p,v-1);if(r)dfpn(r,INF,INF);
  if(r&&r->dn==0){roots.push_back(r);ids.push_back(id);ok++;}
  cout<<"TARGET "<<id<<" "<<(r&&r->dn==0?"NO":r&&r->pn==0?"YES":"UNKNOWN")<<" pool "<<pool.size()<<"\n";
  if(++done%10==0)cout<<"checked "<<done<<" solved "<<ok<<" pool "<<pool.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  if(pool.size()>=poolLimit)break;
 }
 if(!roots.empty()){saveNoBatch(roots,out);ofstream idx(string(out)+".ids");for(int id:ids)idx<<id<<"\n";}
 cout<<"FINAL "<<done<<" solved "<<ok<<" pool "<<pool.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
