// Faster exact child-target decomposition using the in-memory validated
// contract database. Targets are hypotheses; independent checks and exact
// parent correspondence are required before any lower claim.
#define DFPN_LIBRARY
#include "dfpn_native.cpp"
#include <map>
#include <filesystem>
struct Candidate{P p;int b,lo,up;double gap;};
vector<Candidate>B;unordered_map<H,vector<int>> idx;
int put(P p,int b){p=p.reduced();H h=hashp(p);for(int i:idx[h])if(B[i].b==b&&equiv(B[i].p,p))return i;H c=0,phi=0;int st=staticlb(p,&c,&phi);double base=max(double(st),-1.076454-.081455*p.n+1.780707*log2(double(c)));int z=B.size();idx[h].push_back(z);B.push_back({p,b,max(known(p),st),upper(p),base-b});return z;}
void writeP(ostream&out,const P&p){out<<'[';for(int i=0;i<p.n;i++){if(i)out<<',';out<<p.a[i];}out<<']';}
int main(int argc,char**argv){assert(argc==2);string prefix=argv[1];load("oracle.bin");loadSym();loadUpper();loadBack();loadForward();adaptiveIdealMasks=true;int id,n,k,b;while(cin>>id>>n>>k>>b){B.clear();idx.clear();P p;p.n=n;p.k=k;for(int i=0;i<n;i++){unsigned z;cin>>z;p.a[i]=U(z);}p.transpose();auto masks=tightMasks(p,b);map<int,vector<array<int,3>>> chosen;vector<array<int,4>> edges;int raw=0;
for(int x=0;x<n;x++)for(U z=masks[x];z;z&=z-1){raw++;int y=low(z),i=put(p.child(x,y),b-1),j=put(p.child(y,x),b-1);if(B[i].lo>b-1||B[j].lo>b-1)continue;edges.push_back({i,j,x,y});bool a=B[i].up<=b-1,c=B[j].up<=b-1;if(a&&c){cerr<<"BOTH YES candidate "<<id<<' '<<x<<' '<<y<<'\n';continue;}int h=a?j:c?i:B[i].gap>=B[j].gap?i:j;chosen[h].push_back({x,y,h==i?0:1});}
string f=prefix+to_string(id)+"-choice";ofstream out(f+"s.json");out<<"{\"children\":[";for(int i=0;i<int(B.size());i++){auto&r=B[i];if(i)out<<',';out<<"{\"P\":";writeP(out,r.p);out<<",\"k\":"<<r.p.k<<",\"b\":"<<r.b<<",\"lo\":"<<r.lo<<",\"up\":"<<r.up<<",\"gap\":"<<r.gap<<'}';}out<<"],\"edges\":[";bool first=true;for(auto e:edges){if(!first)out<<',';first=false;out<<'['<<e[0]<<','<<e[1]<<','<<e[2]<<','<<e[3]<<']';}out<<"],\"chosen\":{";first=true;for(auto &[z,refs]:chosen){if(!first)out<<',';first=false;out<<'\"'<<z<<"\":[";bool f0=true;for(auto r:refs){if(!f0)out<<',';f0=false;out<<'['<<r[0]<<','<<r[1]<<','<<r[2]<<']';}out<<']';ofstream g(f+"-"+to_string(z)+".txt");auto&r=B[z];g<<r.p.n<<' '<<r.p.k<<' '<<r.b;for(int i=0;i<r.p.n;i++)g<<' '<<r.p.a[i];g<<'\n';}out<<"}}\n";cout<<"CASE "<<id<<" allowed "<<raw<<" chosen exact classes "<<chosen.size()<<'\n';}
}
