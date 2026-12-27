#include<bits/stdc++.h>
using namespace std;using B=bitset<1024>;int R[1024],g[1024];struct P{int a,b;array<int,4>mass;B mask;};vector<P>planes;B orth[1024];
int cell(int x,int a,int b){return __builtin_parity(x&a)+2*__builtin_parity(x&b);}
int main(){for(int &x:R)cin>>x;for(int &x:g)cin>>x;for(int a=0;a<1024;a++)for(int c=0;c<1024;c++)if(!__builtin_parity(a&c))orth[a].set(c);
 int n;cin>>n;for(int i=0;i<n;i++){P p;cin>>p.a>>p.b;p.mask=orth[p.a]&orth[p.b];p.mass={};for(int x=0;x<1024;x++)p.mass[cell(x,p.a,p.b)]+=R[x];planes.push_back(p);}
 int wt,id=0,closed=0;map<int,long long>hist,live;long long modes=0;
 while(cin>>wt){array<int,8>K;for(int &x:K)cin>>x;
  vector<int>Q;for(int x=0;x<1024;x++){bool ok=true;for(int k:K)if(__builtin_parity((k&1023)&x)!=(k>>10)){ok=false;break;}if(ok)Q.push_back(x);}assert(Q.size()==128);
  B seen,avail;for(int k:K)seen.set(k&1023);vector<int>xs;
  for(int x=1;x<1024;x++)if(!seen[x]){bool ok=true;for(int k:K){seen.set(x^(k&1023));if(g[x^(k&1023)]!=g[x]*(1-2*(k>>10)))ok=false;}if(ok){xs.push_back(x);for(int k:K)avail.set(x^(k&1023));}}
  assert(!xs.empty());hist[xs.size()]++;modes+=xs.size();B covered;for(auto&p:planes){if(avail[p.a]||avail[p.b]||avail[p.a^p.b])continue;auto m=p.mass;for(int x:Q)if(R[x])m[cell(x,p.a,p.b)]-=R[x];bool bad=false;for(int h=0;h<4;h++)if(m[h]>(h?52:46))bad=true;if(bad)covered|=p.mask;}
  if(covered.all())closed++;else{live[xs.size()]++;cout<<id<<" "<<xs.size()<<" "<<covered.count();for(int k:K)cout<<" "<<k;for(int x:xs)cout<<" "<<x;cout<<"\n";}
  id++;
 }
 cerr<<"flats "<<id<<" modes "<<modes<<" robust closed "<<closed<<"\nhist";for(auto[n,c]:hist)cerr<<" "<<n<<":"<<c;cerr<<"\nlive";for(auto[n,c]:live)cerr<<" "<<n<<":"<<c;cerr<<endl;
}
