#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){
 static int8_t tr[32768][16];for(int s=1;s<32768;s++){int q=__builtin_ctz((unsigned)s)+1,r=s&(s-1);for(int x=0;x<16;x++)tr[s][x]=tr[r][x]+1-2*(__builtin_popcount(q&x)&1);}
 unordered_set<U> expected;
 for(int P=0;P<32768;P++){
  int qxor=0;for(int x=P;x;x&=x-1)qxor^=__builtin_ctz((unsigned)x)+1;if(qxor)continue;
  int base[16];for(int x=0;x<16;x++)base[x]=-2*(x?-1:15)+tr[P][x];if((2-base[0])&1)continue;int need=((2-base[0])&3)/2;
  for(int s=0;s<32768;s++)if((__builtin_popcount((unsigned)s)&1)==need){int p[16],sq=0;bool ok=true;for(int x=0;x<16;x++){int z=(x?24:40)+4*(base[x]+2*tr[s][x]);if(z<0||z%16){ok=false;break;}p[x]=z/16;assert(p[x]<=8);sq+=p[x]*p[x];}if(!ok||2*sq-25<63)continue;
   for(int z=1;z<16;z++){int c=0;for(int x=0;x<16;x++)c+=p[x]*p[x^z];if(c<32){ok=false;break;}}if(!ok)continue;U v=0;for(int x=0;x<16;x++)v|=U(p[x])<<(4*x);expected.insert(v);
  }
 }
 cerr<<"direct profiles "<<expected.size()<<endl;long long count=0;int classes=0;string tag;
 vector<array<int,16>>maps;for(int a=1;a<16;a++)for(int b=1;b<16;b++)if(a!=b)for(int c=1;c<16;c++)if(c!=a&&c!=b&&c!=(a^b)){int vec[]={0,a,b,a^b,c,a^c,b^c,a^b^c};for(int d=1;d<16;d++)if(find(vec,vec+8,d)==vec+8){array<int,16>p;for(int i=0;i<16;i++)p[i]=vec[i&7]^(i&8?d:0);maps.push_back(p);}}
 while(cin>>tag){int p[16];for(int&x:p)cin>>x;unordered_set<U> orbit;for(auto&m:maps){U z=0;for(int i=0;i<16;i++)z|=U(p[i])<<(4*m[i]);orbit.insert(z);}for(U z:orbit)assert(expected.erase(z)==1);count+=orbit.size();classes++;}
 assert(expected.empty());cout<<"PASS "<<count<<" exact profiles in "<<classes<<" independent GL4 orbits"<<endl;
}
