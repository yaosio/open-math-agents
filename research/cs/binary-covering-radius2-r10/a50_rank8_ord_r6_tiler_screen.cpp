#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
vector<U>planes;struct Tet{U D;int g;};vector<Tet>tet;
int main(){vector<int>L;for(int x=0;x<16;x++)if(__builtin_popcount((unsigned)x)>1)L.push_back(x);int last=L.back();L.pop_back();for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)if((a^b)>b)planes.push_back((1ULL<<a)|(1ULL<<b)|(1ULL<<(a^b)));
 set<U>W;for(auto P:planes)for(int z=1;z<64;z++)if(!(P>>z&1)){U S=P|1,T=S;for(U x=S;x;x&=x-1)T|=1ULL<<(__builtin_ctzll(x)^z);W.insert(T^1);}for(U S:W)for(U x=S;x;x&=x-1){int g=__builtin_ctzll(x);tet.push_back({S^(1ULL<<g),g});}
 cerr<<"planes "<<planes.size()<<" tetra directions "<<tet.size()<<endl;
 map<pair<U,U>,array<int,16>>M;long long full=0,aper=0,have6=0;
 for(int t=0;t<(1<<20);t++){int f[16]={},v=t,types=1;for(int x:L){f[x]=v&3;types|=1<<f[x];f[last]^=f[x];v>>=2;}types|=1<<f[last];if(__builtin_popcount((unsigned)types)<3)continue;full++;
 U missing=~1ULL,sg=0;bool period=false;for(int d=1;d<16;d++){int count[4]={};for(int x=0;x<16;x++)if(x<(x^d))count[f[x]^f[x^d]]++;for(int z=0;z<4;z++){if(count[z]==8)period=true;if(count[z])missing&=~(1ULL<<(d+16*z));if(count[z]==6)sg|=1ULL<<(d+16*z);}}if(period)continue;aper++;if(sg)have6++;
 // at least 4 T plane slots with <=2 intersecting pairs, equality at most one.
 vector<U>P;for(U p:planes)if((p&missing)==p)P.push_back(p);if(P.size()<3)continue;
 pair<U,U>key={missing,sg};if(M.count(key))continue;array<int,16>A;for(int i=0;i<16;i++)A[i]=i|(f[i]<<4);M[key]=A;
 }
 cerr<<"full "<<full<<" aperiodic "<<aper<<" mult6 "<<have6<<" profiles "<<M.size()<<endl;
 long long checked=0,quad=0,surv=0;map<int,int>H;
 for(auto &[key,A]:M){auto [missing,sg]=key;vector<U>P;for(U p:planes)if((p&missing)==p)P.push_back(p);
  vector<U>Q=P;for(auto z:tet)if((sg>>z.g&1)&&__builtin_popcountll(z.D&missing)==5)Q.push_back(z.D);
  bool ok=false;int n=P.size();
  for(int a=0;a<n;a++)for(int b=a;b<n;b++)for(int c=b;c<n;c++)for(int d=c;d<n;d++){
   U R[4]={P[a],P[b],P[c],P[d]};int deg[4]={},cost=0;bool good=true;for(int i=0;i<4;i++)for(int j=0;j<i;j++)if(R[i]&R[j]){deg[i]++;deg[j]++;cost+=R[i]==R[j]?12:8;}
   if(cost>20||*max_element(deg,deg+4)>1)continue;quad++;U Z=P[a]|P[b]|P[c]|P[d];vector<U>opts;for(U q:Q)if(!(q&Z))opts.push_back(q);
   if(opts.empty())continue;
   // Q has two nonzero exact-size fibres at least. Their directions cannot be identical
   // if pair sum loses more than worst shift slack20. For size4 sets even self sum<=7 => loss9,
   // so no exclusion here; keep any possible pair, conservatively.
   ok=true;break;
  }
  if(ok){surv++;H[n]++;cout<<"KEEP "<<n<<" tetraopts "<<Q.size()-n<<" ";for(int x:A)cout<<x<<",";cout<<endl;}
 }
 cerr<<"quad "<<quad<<" surviving profiles "<<surv<<endl;for(auto [n,c]:H)cerr<<"planes "<<n<<" survivors "<<c<<endl;
}
