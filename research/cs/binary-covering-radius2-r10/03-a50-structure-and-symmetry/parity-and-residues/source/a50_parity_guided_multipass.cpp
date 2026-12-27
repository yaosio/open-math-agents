#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using B=bitset<512>;
int P[50],c[512],C[512],dim=9,M=512,need=2;
U e[512],E0[512],used[512],r[50];B R[50],shifted[512];
int pen(int d,int v){return max(0,2-(d==0)-v);}
struct Conflict{int size;B b;};
int main(int argc,char**argv){int limit=argc>1?atoi(argv[1]):INT_MAX;set<array<int,50>>seen;long long possible=0,moves=0,pass=0,walsh=0,obstruct=0;int id=0;
while(id<limit&&cin>>P[0]){for(int i=1;i<50;i++)cin>>P[i];id++;
fill(c,c+512,0);fill(e,e+512,0);fill(used,used+512,0);
for(int i=0;i<50;i++)for(int j=0;j<i;j++){int d=P[i]^P[j];c[d]++;U a=(1ULL<<i)|(1ULL<<j);e[d]^=a;used[d]|=a;}
bool base=true;for(int d=0;d<M;d++)if(pen(d,c[d]))base=false;if(!base){cerr<<"noncover input";return 2;}
vector<Conflict>conf;
int passes=argc>2?atoi(argv[2]):2;
for(int pass=0;pass<passes;pass++){fill(r,r+50,0);
for(int j=0;j<M;j++){int d=(j*(2*pass+1)+pass*37)&511;if(c[d]==2-(d==0)){
 U x=e[d]|(1ULL<<50);B b;b[d]=1;
 while(x&((1ULL<<50)-1)){int k=63-__builtin_clzll(x&((1ULL<<50)-1));if(!r[k]){r[k]=x;R[k]=b;x=0;break;}x^=r[k];b^=R[k];}
 if(x){assert(x==(1ULL<<50));conf.push_back({int(b.count()),b});}
}}}
sort(conf.begin(),conf.end(),[](auto&a,auto&b){return a.size<b.size;});
B allowed[50];for(auto&v:allowed)v.set();bool cache[512]={};
for(auto&ob:conf){
 U a=0;B p;
 for(int d=ob.b._Find_first();d<512;d=ob.b._Find_next(d)){
  a|=used[d];if(!cache[d]){shifted[d].reset();for(int x:P)shifted[d].set(x^d);cache[d]=true;}p|=shifted[d];
 }
 // If old point is not on an edge of a contradiction, new point
 // must introduce an edge in a bucket of that contradiction.
 for(int i=0;i<50;i++)if(!(a>>i&1))allowed[i]&=p;
}
obstruct+=conf.size();
int W[512];for(int u=1;u<M;u++){int v=0;for(int p:P)v+=__builtin_parity(u&p)?-1:1;W[u]=v;}
for(int i=0;i<50;i++){if(i&&P[i]==P[i-1])continue;int a=P[i];allowed[i].reset(a);possible+=511;moves+=allowed[i].count();copy(e,e+512,E0);for(int j=0;j<50;j++)if(j!=i){c[a^P[j]]--;E0[a^P[j]]^=(1ULL<<i)|(1ULL<<j);}int s=0;for(int d=0;d<M;d++)s+=pen(d,c[d]);
for(int p=allowed[i]._Find_first();p<512;p=allowed[i]._Find_next(p)){
int t=0;for(int j=0;j<50;j++)if(j!=i){int d=p^P[j];if(c[d]<2-(d==0))t++;c[d]++;}
bool good=s==t;for(int j=0;j<50;j++)if(j!=i)c[p^P[j]]--;if(!good)continue;pass++;
// Early parity screen of the actual resulting projection; avoid writing dead profiles.
copy(c,c+512,C);for(int j=0;j<50;j++)if(j!=i){C[p^P[j]]++;E0[p^P[j]]^=(1ULL<<i)|(1ULL<<j);}
fill(r,r+50,0);
for(int d=0;d<M;d++)if(C[d]==2-(d==0)){U x=E0[d]|(1ULL<<50);while(x&((1ULL<<50)-1)){int k=63-__builtin_clzll(x&((1ULL<<50)-1));if(!r[k]){r[k]=x;x=0;break;}x^=r[k];}if(x){good=false;break;}}
for(int j=0;j<50;j++)if(j!=i)E0[p^P[j]]^=(1ULL<<i)|(1ULL<<j);
if(!good)continue;
for(int u=1;u<M;u++){int w=W[u];if(__builtin_parity(u&(p^a)))w+=__builtin_parity(u&a)?2:-2;if(abs(w)>18){good=false;break;}}if(!good)continue;walsh++;
array<int,50>A;copy(P,P+50,A.begin());A[i]=p;sort(A.begin(),A.end());if(seen.insert(A).second){for(int x:A)cout<<x<<" ";cout<<endl;}
}for(int j=0;j<50;j++)if(j!=i)c[a^P[j]]++;}
}
cerr<<"inputs "<<id<<" contradictions "<<obstruct<<" rawmoves "<<possible<<" survived "<<moves<<" cover "<<pass<<" parity_and_walsh "<<walsh<<" unique "<<seen.size()<<"\n";
}
