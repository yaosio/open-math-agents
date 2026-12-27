#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
unordered_set<U> allowed;
int q[32][32],a[12]={1,2,4,8,16};
long long total=0,min3=0,survive=0,zero=0;
void work(){
 total++;
 for(int u=1;u<32;u++){int w=__builtin_popcount((unsigned)u);for(int i=5;i<12&&w<4;i++)w+=__builtin_parity(u&a[i]);if(w<4)return;}
 min3++;
 // root mass>=8 at k5 already independently ruled out
 if(a[5]==0)zero++;
 uint32_t cent=~0U;
 for(int v=1;v<32;v++){
  int b[12];for(int i=0;i<12;i++)b[i]=q[v][a[i]];
  sort(b,b+12);if(b[0]!=0)continue;
  U k=0;for(int i=1;i<12;i++)k=(k<<4)|b[i];
  uint32_t mask=0;for(int c=0;c<32;c++)if((cent>>c&1)&&allowed.count((k<<4)|q[v][c]))mask|=1U<<c;cent=mask;if(!cent)return;
 }
 survive++;cout<<"KEEP ";for(int x:a)cout<<x<<",";cout<<" cent "<<cent<<"\n";
}
void rec(int i,int v){if(i==12){work();return;}for(;v<32;v++){if(v==0||(v&(v-1))==0)continue;a[i]=v;rec(i+1,v+1);}}
int main(){U k;while(cin>>k)allowed.insert(k);
 for(int v=1;v<32;v++){int p=__builtin_ctz(v);for(int x=0;x<32;x++){int y=x;if((x>>p)&1)y^=v;q[v][x]=(y&((1<<p)-1))|((y>>(p+1))<<p);}}
 rec(5,0);cerr<<"total "<<total<<" min3 "<<min3<<" zero "<<zero<<" survive "<<survive<<"\n";
}
