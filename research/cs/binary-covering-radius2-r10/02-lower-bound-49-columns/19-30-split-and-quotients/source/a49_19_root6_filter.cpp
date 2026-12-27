#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
unordered_map<U,unsigned> allowed;
int q[32][32],a[13]={1,2,4,8,16};long long total=0,min4=0,survive=0,marked=0;
void work(){
 total++;
 for(int u=1;u<32;u++){int w=__builtin_popcount((unsigned)u);for(int i=5;i<13&&w<4;i++)w+=__builtin_parity(u&a[i]);if(w<4)return;}
 min4++;uint32_t cent=~0U;
 for(int v:a){
  int b[12],j=0;for(int x:a)if(x!=v)b[j++]=q[v][x];assert(j==12);sort(b,b+12);
  U k=0;for(int x:b)k=(k<<4)|x;auto it=allowed.find(k);if(it==allowed.end())return;
  uint32_t mask=0;for(int c=0;c<32;c++)if((cent>>c&1)&&(it->second>>q[v][c]&1))mask|=1U<<c;
  cent=mask;if(!cent)return;
 }
 survive++;marked+=__builtin_popcount(cent);cout<<"KEEP ";for(int x:a)cout<<x<<",";cout<<" cent "<<cent<<"\n";
}
void rec(int i,int v){if(i==13){work();return;}for(;v<32;v++){if(v==0||(v&(v-1))==0)continue;a[i]=v;rec(i+1,v+1);}}
int main(){
 vector<array<int,16>> G;
 for(int a=1;a<16;a++)for(int b=1;b<16;b++)if(b!=a)for(int c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b))for(int d=1;d<16;d++)if(d!=a&&d!=b&&d!=c&&d!=(a^b)&&d!=(a^c)&&d!=(b^c)&&d!=(a^b^c)){
  array<int,16> g;for(int x=0;x<16;x++)g[x]=((x&1)?a:0)^((x&2)?b:0)^((x&4)?c:0)^((x&8)?d:0);G.push_back(g);
 }
 assert(G.size()==20160);int cent,C[12];while(cin>>cent){for(int&x:C)cin>>x;for(auto&g:G){int b[12];for(int j=0;j<12;j++)b[j]=g[C[j]];sort(b,b+12);U k=0;for(int x:b)k=(k<<4)|x;allowed[k]|=1U<<g[cent];}}
 cerr<<"allowed labelled "<<allowed.size()<<"\n";
 for(int v=1;v<32;v++){int p=__builtin_ctz(v);for(int x=0;x<32;x++){int y=x;if((x>>p)&1)y^=v;q[v][x]=(y&((1<<p)-1))|((y>>(p+1))<<p);}}
 rec(5,0);cerr<<"total "<<total<<" min4 "<<min4<<" survive "<<survive<<" marked "<<marked<<"\n";
}
