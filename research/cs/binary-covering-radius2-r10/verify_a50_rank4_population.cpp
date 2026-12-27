#include<bits/stdc++.h>
using namespace std;using U=uint64_t;int main(){
 static int8_t tr[32768][16];for(int s=1;s<32768;s++){int q=__builtin_ctz((unsigned)s)+1,r=s&(s-1);for(int x=0;x<16;x++)tr[s][x]=tr[r][x]+1-2*(__builtin_popcount(q&x)&1);}
 unordered_set<U> expected;string tag;while(cin>>tag){int i,p[16];cin>>i;for(int&x:p)cin>>x;U z=0;for(int x=0;x<16;x++)z|=U(p[x^i])<<(4*x);expected.insert(z);}
 long long parity=0,raw=0,nonneg=0,profs=0,marked=0;
 for(int P=0;P<32768;P++){
  int qxor=0;for(int x=P;x;x&=x-1)qxor^=__builtin_ctz((unsigned)x)+1;if(qxor)continue;parity++;
  int base[16];for(int x=0;x<16;x++)base[x]=-2*(x? -1:15)+tr[P][x];
  int need=((2-base[0])&3)/2;if(((2-base[0])&1))continue;
  for(int s=0;s<32768;s++)if((__builtin_popcount((unsigned)s)&1)==need){raw++;int p[16],sq=0,occ=0;bool ok=true;
   for(int x=0;x<16;x++){int z=(x?24:40)+4*(base[x]+2*tr[s][x]);if(z<0||z%16){ok=false;break;}p[x]=z/16;assert(p[x]<=8);sq+=p[x]*p[x];occ+=p[x]>0;}
   if(!ok)continue;nonneg++;
   for(int q=1;q<16;q++){int c=0;for(int x=0;x<16;x++)c+=p[x]*p[x^q];if(c<32){ok=false;break;}}
   if(!ok)continue;
   bool any=false;for(int i=0;i<16;i++)if(sq+p[i]*p[i]-25+occ-(p[i]>0)>=63){U z=0;for(int x=0;x<16;x++)z|=U(p[x^i])<<(4*x);assert(expected.erase(z)==1);marked++;any=true;}
   profs+=any;
  }
 }
 assert(expected.empty());cout<<"PASS direct Fourier integrality reduction parity "<<parity<<" integer spectra "<<raw<<" nonnegative "<<nonneg<<" profiles "<<profs<<" marked "<<marked<<endl;
}
