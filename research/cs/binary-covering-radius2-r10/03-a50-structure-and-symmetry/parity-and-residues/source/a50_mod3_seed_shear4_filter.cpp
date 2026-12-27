#include<bits/stdc++.h>
using namespace std;using B=bitset<1024>;using U=uint64_t;int R[1024],g[1024],q[64];B orth[1024];struct P{int a,b;array<int,4>mass;B mask;};vector<P>planes;
int cell(int x,int a,int b){return __builtin_parity(x&a)+2*__builtin_parity(x&b);}
int main(){for(int &x:R)cin>>x;for(int &x:g)cin>>x;for(int a=0;a<1024;a++)for(int c=0;c<1024;c++)if(!__builtin_parity(a&c))orth[a].set(c);
 int n;cin>>n;for(int i=0;i<n;i++){int a,b;cin>>a>>b;P p;p.a=a;p.b=b;p.mask=orth[a]&orth[b];p.mass={};for(int x=0;x<1024;x++)p.mass[cell(x,a,b)]+=R[x];planes.push_back(p);}
 int weight,id=0,closed=0;map<int,long long>hist,live;long long realmode=0;
 while(cin>>weight){for(int &x:q)cin>>x;
  vector<int>H={0},basis;for(int d:q){d^=q[0];if(find(H.begin(),H.end(),d)!=H.end())continue;int m=H.size();for(int i=0;i<m;i++)H.push_back(H[i]^d);basis.push_back(d);}assert(H.size()==64);
  vector<int>K;for(int u=0;u<1024;u++){bool ok=true;for(int h:basis)if(__builtin_parity(u&h)){ok=false;break;}if(ok)K.push_back(u);}assert(K.size()==16);
  B seen;for(int u:K)seen.set(u);vector<int>xs;int mode[1024];fill(mode,mode+1024,-1);
  for(int x=1;x<1024;x++)if(!seen[x]){bool ok=true;for(int u:K){seen.set(x^u);if(g[x^u]!=g[x]*(1-2*__builtin_parity(u&q[0])))ok=false;}if(ok){for(int u:K)mode[x^u]=xs.size();xs.push_back(x);}}
  assert(!xs.empty()&&xs.size()<64);hist[xs.size()]++;realmode+=xs.size();B covered;vector<pair<U,int>>clauses;
  for(int j=0;j<(int)planes.size();j++){auto&p=planes[j];auto m=p.mass;for(int x:q)m[cell(x,p.a,p.b)]-=R[x];bool bad=false;for(int i=0;i<4;i++)if(m[i]>(i?52:46))bad=true;if(!bad)continue;
   U mask=0;for(int u:{p.a,p.b,p.a^p.b})if(mode[u]>=0)mask|=1ULL<<mode[u];
   if(!mask)covered|=p.mask;else clauses.push_back({mask,j});
  }
  if(covered.all())closed++;else{live[xs.size()]++;cout<<id<<" "<<xs.size()<<" "<<covered.count()<<" "<<clauses.size();for(int x:q)cout<<" "<<x;for(int x:xs)cout<<" "<<x;for(auto [m,j]:clauses)cout<<" "<<m<<" "<<j;cout<<"\n";}
  id++;
 }
 cerr<<"flats "<<id<<" modes "<<realmode<<" robust closed "<<closed<<"\nhist";for(auto[n,c]:hist)cerr<<" "<<n<<":"<<c;cerr<<"\nlive";for(auto[n,c]:live)cerr<<" "<<n<<":"<<c;cerr<<endl;
}
