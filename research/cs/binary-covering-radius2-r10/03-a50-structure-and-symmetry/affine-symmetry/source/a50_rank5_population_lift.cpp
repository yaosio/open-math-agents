#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int comp(int a,int z){int k=__builtin_ctz((unsigned)z);if(a>>k&1)a^=z;return (a&((1<<k)-1))|((a>>(k+1))<<k);}
int main(){
 static int8_t tr[65536][16];for(int s=1;s<65536;s++){int q=__builtin_ctz((unsigned)s),r=s&(s-1);for(int x=0;x<16;x++)tr[s][x]=tr[r][x]+1-2*(__builtin_popcount(q&x)&1);}
 vector<array<int,16>> prof;vector<int> by[65536];string tag;
 while(cin>>tag){array<int,16>p;int mask=0;for(int i=0;i<16;i++){cin>>p[i];if(p[i]&1)mask|=1<<i;}by[mask].push_back(prof.size());prof.push_back(p);}
 long long parity=0,raw=0,matches=0,absPass=0,shearPass=0,crossPass=0,marked=0,markpass=0;map<int,long long>hist;
 unordered_set<U> seen; // encode normalized p5 populations when each <=3? use string instead
 unordered_set<string> out;
 for(int P=0;P<65536;P++){
  int qxor=0;for(int x=P;x;x&=x-1)qxor^=__builtin_ctz((unsigned)x);if(qxor)continue;
  int b[16];for(int x=0;x<16;x++)b[x]=-(x?0:32)+tr[P][x];if(b[0]&1)continue;int need=((-b[0])&3)/2;parity++;
  for(int s=0;s<65536;s++)if((__builtin_popcount((unsigned)s)&1)==need){
   raw++;int g[16],mask=0;for(int x=0;x<16;x++){g[x]=(b[x]+2*tr[s][x])/4+(x==0);mask|=(g[x]&1)<<x;}
   if(by[mask].empty())continue;matches++;
   // Normalize by a linear shear of new bit on old 4-bit coordinate.
   unsigned span=1;bool ok=true;for(int x=1;x<16;x++)if(g[x]&&!(span>>x&1)){if(g[x]<0){ok=false;break;}unsigned old=span;for(int j=0;j<16;j++)if(old>>j&1)span|=1u<<(j^x);}
   if(!ok)continue;shearPass++;
   for(int j:by[mask]){
    auto&p=prof[j];bool good=true;for(int a=0;a<16;a++)if(abs(g[a])>p[a]){good=false;break;}if(!good)continue;absPass++;
    int q[32],sq=0,occ=0;for(int a=0;a<16;a++){q[a]=(p[a]+g[a])/2;q[a+16]=(p[a]-g[a])/2;sq+=q[a]*q[a]+q[a+16]*q[a+16];occ+=(q[a]>0)+(q[a+16]>0);}
    int C[32]={};for(int z=1;z<32;z++){int c=0;for(int a=0;a<32;a++)c+=q[a]*q[a^z];C[z]=c/2;if(C[z]<8){good=false;break;}}if(!good)continue;crossPass++;
    for(int r=0;r<32;r++){
     int a0=2*q[r],cap=min(31,a0*(a0-1)/2-3*max(0,a0-7));for(int y=0;y<32;y++)if(y!=r&&q[y])cap+=2*min(15,q[y]*(q[y]-1)/2)+1;
     if(cap<31)continue;marked++;
     for(int z=1;z<32;z++)if(C[z]==8){
      int e=2*q[r]*q[r^z],xorv=0;
      for(int a=0;a<32;a++){int b=a^z;if(a>=b||a==r||b==r)continue;if((q[a]*q[b])&1)xorv^=comp(a^r,z);}
      if((e==0&&xorv!=0)||(e==2&&xorv==0)){good=false;break;}
     }
     if(!good){good=true;continue;}
     string v;for(int a=0;a<32;a++)v+=char(q[a^r]);if(out.insert(v).second){markpass++;hist[a0]++;}
    }
   }
  }
 }
 for(auto &v:out){cout<<"PROFILE";for(unsigned char x:v)cout<<" "<<(int)x;cout<<'\n';}
 cerr<<"parent "<<prof.size()<<" parity "<<parity<<" raw "<<raw<<" mask "<<matches<<" shear "<<shearPass<<" bounded "<<absPass<<" cross "<<crossPass<<" marks "<<marked<<" distinct "<<markpass<<" fixedhist";for(auto [a,n]:hist)cerr<<" "<<a<<":"<<n;cerr<<endl;
}
