#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
int main(){
 vector<U> planes; for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)if(b<(a^b)) planes.push_back((1ull<<a)|(1ull<<b)|(1ull<<(a^b)));
 constexpr U vert=(1ull<<16)|(1ull<<32)|(1ull<<48);
 assert(planes.size()==651);vector<int> idx;for(int i=0;i<651;i++)if(!(planes[i]&vert))idx.push_back(i);
 vector<int> sites;for(int x=1;x<15;x++)if(x&(x-1))sites.push_back(x);assert(sites.size()==10);
 uint64_t num=0,aper=0,hole=0,cand=0,success=0; int maxplanes=0,mind=63;
 for(int m=0;m<(1<<20);m++){
  int f[16]={};for(int i=0;i<10;i++){f[sites[i]]=m>>(2*i)&3;f[15]^=f[sites[i]];}
  int values=0;for(int y:f)values|=1<<y;
  if(__builtin_popcount((unsigned)values)<3)continue;num++;
  U D=0; bool period=false;
  for(int h=1;h<16;h++){
   int ds=0;for(int x=0;x<16;x++)if(x<(x^h)) ds|=1<<(f[x]^f[x^h]);
   if(!(ds&(ds-1))){period=true;break;}
   for(int y=0;y<4;y++)if(ds>>y&1)D|=1ull<<(h+16*y);
  }
  if(period)continue;aper++;mind=min(mind,__builtin_popcountll(D));if(__builtin_popcountll(D)>42)continue;hole++;
  vector<U> ps;for(int i:idx)if(!(planes[i]&D)) ps.push_back(planes[i]);maxplanes=max(maxplanes,(int)ps.size());
  if(ps.size()<6)continue;cand++;
  function<bool(int,int,U)> dfs=[&](int i,int n,U used){
   if(!n)return true;
   if((int)ps.size()-i<n||__builtin_popcountll(~(used|D))<3*n)return false;
   for(int j=i;j<=(int)ps.size()-n;j++)if(!(ps[j]&used)){
    if(dfs(j+1,n-1,used|ps[j]))return true;
   }return false;
  };
  if(dfs(0,6,vert)){success++;if(success<=10){cout<<"survivor "<<m<<" D="<<__builtin_popcountll(D)<<" planes="<<ps.size()<<"\n";}}
 }
 cout<<"rank6 "<<num<<" aperiodic "<<aper<<" holes "<<hole<<" candidates "<<cand<<" maximum planes besides vertical "<<maxplanes<<" minD "<<mind<<" success "<<success<<"\n";
}
