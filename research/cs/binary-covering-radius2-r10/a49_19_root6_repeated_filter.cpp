#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
unordered_map<U,unsigned> allowed[2];
int q[32][32],a[13]={1,2,4,8,16},C[32]={};long long total=0,min4=0,survive=0,marked=0,bydup[4]={};
void work(int dup){
 if(!dup)return; // distinct branch already handled separately
 total++;
 for(int u=1;u<32;u++){int w=__builtin_popcount((unsigned)u);for(int i=5;i<13&&w<4;i++)w+=__builtin_parity(u&a[i]);if(w<4)return;}
 min4++;uint32_t cent=~0U;
 for(int m=2;m>=1;m--)for(int v=1;v<32;v++)if(C[v]==m){
  int b[12],j=0;for(int x:a)if(x!=v)b[j++]=q[v][x];assert(j==13-m);sort(b,b+j);
  U k=0;for(int z=0;z<j;z++)k=(k<<4)|b[z];auto it=allowed[m-1].find(k);if(it==allowed[m-1].end())return;
  uint32_t mask=0;for(int c=0;c<32;c++)if((cent>>c&1)&&(it->second>>q[v][c]&1))mask|=1U<<c;
  cent=mask;if(!cent)return;
 }
 survive++;bydup[dup]++;marked+=__builtin_popcount(cent);cout<<"KEEP ";for(int x:a)cout<<x<<",";cout<<" cent "<<cent<<"\n";
}
void rec(int i,int v,int dup){if(i==13){work(dup);return;}for(;v<32;v++){if(C[v]==2||(C[v]==1&&dup==3))continue;int d=C[v]?1:0;C[v]++;a[i]=v;rec(i+1,v,dup+d);C[v]--;}}
int main(){
 vector<array<int,16>> G;
 for(int a=1;a<16;a++)for(int b=1;b<16;b++)if(b!=a)for(int c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))for(int d=1;d<16;d++)if(d!=a&&d!=b&&d!=c&&d!=(a^b)&&d!=(a^c)&&d!=(b^c)&&d!=(a^b^c)){
  array<int,16> g;for(int x=0;x<16;x++)g[x]=((x&1)?a:0)^((x&2)?b:0)^((x&4)?c:0)^((x&8)?d:0);G.push_back(g);
 }
 assert(G.size()==20160);
 for(int k=0;k<2;k++){
  ifstream f(k?"a49-19-root8-marked-profiles.in":"a49-19-root7-marked-profiles.in");int cent,A[12];while(f>>cent){for(int i=0;i<12-k;i++)f>>A[i];for(auto&g:G){int b[12];for(int j=0;j<12-k;j++)b[j]=g[A[j]];sort(b,b+12-k);U z=0;for(int i=0;i<12-k;i++)z=(z<<4)|b[i];allowed[k][z]|=1U<<g[cent];}}
  cerr<<"allowed "<<k<<" labelled "<<allowed[k].size()<<"\n";
 }
 for(int v=1;v<32;v++){int p=__builtin_ctz(v);for(int x=0;x<32;x++){int y=x;if((x>>p)&1)y^=v;q[v][x]=(y&((1<<p)-1))|((y>>(p+1))<<p);}}
 for(int i=0;i<5;i++)C[a[i]]=1;
 rec(5,1,0);cerr<<"total "<<total<<" min4 "<<min4<<" survive "<<survive<<" marked "<<marked<<" bydup "<<bydup[1]<<","<<bydup[2]<<","<<bydup[3]<<"\n";
}
