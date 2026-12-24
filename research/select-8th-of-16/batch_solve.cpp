#define DFPN_LIBRARY
#include "dfpn_native.cpp"
#include <filesystem>
int main(int argc,char**argv){
 const char*out=argc>1?argv[1]:"projection-batch";int secs=argc>2?atoi(argv[2]):6;poolLimit=argc>3?stoull(argv[3]):200000;
 std::filesystem::create_directories(out);
 load("oracle.bin");loadSym();loadUpper();loadBack();loadForward();adaptiveIdealMasks=true;
 int id,n,k,b;
 while(cin>>id>>n>>k>>b){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned z;cin>>z;p.a[i]=U(z);}p.transpose();
  pool.clear();tt.clear();compactYes.clear();proof.clear();proofIds.clear();noProof.clear();noIds.clear();abortSearch=false;
  auto start=chrono::steady_clock::now();deadline=start+chrono::seconds(secs);
  Node*r=getNode(p,b);assert(r);dfpn(r,INF,INF);
  string st=r->pn==0?"YES":r->dn==0?"NO":"UNKNOWN";
  cout<<"TARGET "<<id<<" "<<st<<" nodes "<<pool.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
  string path=string(out)+"/"+to_string(id);
  if(r->pn==0)saveProof(r,(path+"-yes.json").c_str());
  if(r->dn==0)saveNoProof(r,(path+"-no.json").c_str());
 }
}
