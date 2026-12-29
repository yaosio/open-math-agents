// Exact 4D line-free subset count by supermask zeta + inclusion-exclusion.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;using U=__uint128_t;using I=__int128_t;
string show(U x){if(!x)return"0";string s;while(x){s.push_back('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
int main(){auto t=chrono::steady_clock::now();vector<int>V;for(int m=0;m<512;m++){bool ok=true;for(int c=0;c<3;c++){int r=7<<(3*c),q=(1<<c)|(1<<(c+3))|(1<<(c+6));if((m&r)==r||(m&q)==q){ok=false;break;}}if(ok)V.push_back(m);}
 const int N=1<<27;vector<uint32_t>Z(N,0);vector<uint32_t>L;L.reserve(10323979);
 for(int a:V)for(int b:V)for(int c:V)if(!(a&b&c)){uint32_t z=a|(b<<9)|(c<<18);Z[z]=1;L.push_back(z);}
 cerr<<"3D "<<L.size()<<" generation "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
 for(int b=0;b<27;b++){int d=1<<b;for(int i=0;i<N;i+=2*d)for(int j=0;j<d;j++)Z[i+j]+=Z[i+j+d];}
 cerr<<"zeta "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
 I ans=0,forced=0;uint32_t R=1|(1<<9);
 for(uint32_t q:L){U a=Z[q],b=Z[q|R],v=a*a*a,w=a*a*b;if(__builtin_popcount(q)&1){ans-=v;forced-=w;}else{ans+=v;forced+=w;}}
 cout<<"4D "<<show(ans)<<" anchored "<<show(forced)<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
