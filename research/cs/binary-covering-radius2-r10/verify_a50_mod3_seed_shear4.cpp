#include<bits/stdc++.h>
using namespace std;using B=bitset<1024>;int R[1024],g[1024],q[64],xs[64];B orth[1024];map<pair<int,int>,array<int,4>> cache;
int cell(int x,int a,int b){return __builtin_parity(x&a)+2*__builtin_parity(x&b);}
bool eqm(int a,int b,int *delta){auto key=make_pair(a,b);auto it=cache.find(key);if(it==cache.end()){array<int,4> m={};for(int x=0;x<1024;x++)m[cell(x,a,b)]+=R[x];it=cache.emplace(key,m).first;}auto m=it->second;for(int j=0;j<64;j++)m[cell(q[j],a,b)]+=delta[j];int f[3]={m[0]-m[1]+m[2]-m[3],m[0]+m[1]-m[2]-m[3],m[0]-m[1]-m[2]+m[3]};assert(f[0]%3==0&&f[1]%3==0&&f[2]%3==0);for(int i=0;i<4;i++)if(m[i]>(i?52:46)||((i?52:46)-m[i])%3)return true;return false;}
int main(int argc,char**argv){ifstream proofs(argv[1]);for(int &x:R)cin>>x;for(int &x:g)cin>>x;for(int a=0;a<1024;a++)for(int c=0;c<1024;c++)if(!__builtin_parity(a&c))orth[a].set(c);int n;cin>>n;vector<pair<int,int>> seed;for(int i=0,a,b;i<n;i++){cin>>a>>b;seed.push_back({a,b});}cin>>n;for(int i=0,a,b;i<n;i++)cin>>a>>b;
 long long checked=0,illegal=0,candidates=0,modes=0;int id=0,nflat=0;long long robust=0;string word;int idi=-1,ss=-1,N=0;auto next=[&](){if(!(proofs>>word>>idi>>ss>>N))idi=-1;};next();while(cin>>id>>n){for(int &x:q)cin>>x;for(int i=0;i<n;i++)cin>>xs[i];
 // Directly enumerate all affine restrictions giving modes on this exact flat.
 int origin=q[0];vector<int>H={0},basis;for(int d:q){d^=origin;if(find(H.begin(),H.end(),d)!=H.end())continue;int m=H.size();for(int i=0;i<m;i++)H.push_back(H[i]^d);basis.push_back(d);}assert(H.size()==64);
 vector<int>K;for(int u=0;u<1024;u++){bool ok=true;for(int h:basis)if(__builtin_parity(u&h)){ok=false;break;}if(ok)K.push_back(u);}assert(K.size()==16);
 B seen;for(int u:K)seen.set(u);vector<int>actual;
 for(int x=1;x<1024;x++)if(!seen[x]){bool ok=true;for(int u:K){seen.set(x^u);if(g[x^u]!=g[x]*(1-2*__builtin_parity(u&origin)))ok=false;}if(ok)actual.push_back(x);}
 assert(actual==vector<int>(xs,xs+n));modes+=n;
 for(int s=1;s<(1<<n);s++){candidates++;int delta[64];bool bad=false;for(int j=0;j<64;j++){int v=R[q[j]];for(int i=0;i<n;i++)if(s>>i&1)v-=g[xs[i]]*(1-2*__builtin_parity(xs[i]&q[j]));v=(v%3+3)%3;if(q[j]==0&&v)bad=true;delta[j]=v-R[q[j]];}if(bad){illegal++;continue;}
  if(idi!=id||ss!=s){B cv;for(auto[a,b]:seed){ // no assumptions on revised residues
 auto key=make_pair(a,b);auto it=cache.find(key);if(it==cache.end()){array<int,4> m={};for(int x=0;x<1024;x++)m[cell(x,a,b)]+=R[x];it=cache.emplace(key,m).first;}auto m=it->second;for(int j=0;j<64;j++)m[cell(q[j],a,b)]+=delta[j];
 if((m[0]-m[1]+m[2]-m[3])%3||(m[0]+m[1]-m[2]-m[3])%3||(m[0]-m[1]-m[2]+m[3])%3)continue;
 for(int i=0;i<4;i++)if(m[i]>(i?52:46)||((i?52:46)-m[i])%3){cv|=orth[a]&orth[b];break;}
 }assert(cv.all());robust++;continue;}
 assert(word=="PROOF"&&idi==id&&ss==s);B covered;for(int i=0,a,b;i<N;i++){assert(proofs>>a>>b);assert(a&&b&&a!=b&&eqm(a,b,delta));covered|=orth[a]&orth[b];}assert(covered.all());checked++;next();
 }
 nflat++;
 }
 string rest;assert(idi==-1);cout<<"PASS flats "<<nflat<<" modes "<<modes<<" candidates "<<candidates<<" illegal "<<illegal<<" exact centroid certificates "<<checked<<" robust "<<robust<<endl;
}
