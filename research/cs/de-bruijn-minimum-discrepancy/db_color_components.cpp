#include <bits/stdc++.h>
using namespace std;
struct Edge {int a,b,s,t;};
int main(int argc,char**argv){
 if(argc!=3 && argc!=4)return 2;bool components=argc==4;ifstream f(argv[1],ios::binary);int L,k,m,O,B,C;f.read((char*)&L,4);f.read((char*)&k,4);f.read((char*)&m,4);f.read((char*)&O,4);f.read((char*)&B,4);f.read((char*)&C,4);
 auto read=[&](size_t n){vector<int>x(n);f.read((char*)x.data(),4*n);if(!f)exit(3);return x;};
 auto oid=read(L),corecol=read(L),corebuf=read(L),owner=read(C),ids=read(O*B),shift=read(B*k*k);
 vector<vector<pair<int,int>>> D(O);for(int i=0;i<O;i++)for(int d=0;d<B;d++)if(ids[i*B+d]>=0)D[i].emplace_back(d,ids[i*B+d]);
 vector<Edge> e;size_t raw=0;vector<int> uf(C);iota(uf.begin(),uf.end(),0);auto root=[&](int a){while(uf[a]!=a){uf[a]=uf[uf[a]];a=uf[a];}return a;};
 auto attach=[&](int s,int t,int a,int b,int d,int x){int z=shift[(d*k+a)*k+b];if(z<0)return;int y=corecol[t]>=0?(z==corebuf[t]?corecol[t]:-1):ids[oid[t]*B+z];if(y<0||owner[x]==owner[y])return;if(components){x=root(x);y=root(y);uf[x]=y;raw++;return;}if(x<y)e.push_back({x,y,s,t});else e.push_back({y,x,t,s});raw++;};
 // Iterate each unordered pair of equal-tail words exactly once.
 for(int h=0;h<m;h++)for(int a=0;a<k;a++)for(int b=a+1;b<k;b++){
  int s=a*m+h,t=b*m+h,aa=(a+1)%k,bb=(b+1)%k;
  if(corecol[s]>=0)attach(s,t,aa,bb,corebuf[s],corecol[s]);
  else for(auto [d,x]:D[oid[s]])attach(s,t,aa,bb,d,x);
 }
 if(components){for(int &x:uf)x=root(x);ofstream g(argv[2],ios::binary);g.write((char*)uf.data(),4*C);cout<<"component scan "<<raw<<" contacts, "<<C<<" states\n";return 0;}
 sort(e.begin(),e.end(),[](auto x,auto y){return tie(x.a,x.b,x.s,x.t)<tie(y.a,y.b,y.s,y.t);});
 e.erase(unique(e.begin(),e.end(),[](auto x,auto y){return x.a==y.a&&x.b==y.b;}),e.end());
 ofstream g(argv[2],ios::binary);g.write((char*)e.data(),e.size()*sizeof(Edge));cout<<"raw "<<raw<<" unique "<<e.size()<<" colors "<<C<<" bytes "<<e.size()*sizeof(Edge)<<"\n";
}
