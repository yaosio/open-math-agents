#include <bits/stdc++.h>
using namespace std;using U=uint32_t;
int main(){vector<U> V;set<U> v;for(int a=1;a<32;a++)for(int b=a+1;b<32;b++)v.insert(1u|1u<<a|1u<<b|1u<<(a^b));V.assign(v.begin(),v.end());assert(V.size()==155);
 U A=0;for(int a=1;a<=3;a++)for(int b:{4,8,12})A|=1u<<(a^b);assert(__builtin_popcount(A)==9);
 set<U> all;for(int i=0;i<155;i++)for(int j=0;j<i;j++)if((V[i]&V[j])==1u){U s=0;for(U x=V[i]&~1u;x;x&=x-1)for(U y=V[j]&~1u;y;y&=y-1)s|=1u<<(__builtin_ctz(x)^__builtin_ctz(y));assert(__builtin_popcount(s)==9);for(int z=0;z<32;z++){U m=0;for(U x=s;x;x&=x-1)m|=1u<<(__builtin_ctz(x)^z);if(__builtin_popcount(m&A)<=1)all.insert(m);}}
 vector<U>L(all.begin(),all.end());cout<<"candidate 9sets "<<L.size()<<endl;
 vector<vector<int>> stab;for(int swap=0;swap<2;swap++)for(int a=1;a<4;a++)for(int b=1;b<4;b++)if(a!=b)for(int c=1;c<4;c++)for(int d=1;d<4;d++)if(c!=d)for(int h=0;h<16;h++){
  vector<int> img={swap?a*4:a,swap?b*4:b,swap?c:c*4,swap?d:d*4,16^h};vector<int> m(32);for(int x=0;x<32;x++)for(int i=0;i<5;i++)if(x>>i&1)m[x]^=img[i];stab.push_back(m);
 }assert(stab.size()==1152);
 int classes=0,feasible=0;long long tests=0,near=0;auto t=chrono::steady_clock::now();
 while(!all.empty()){U B=*all.begin();++classes;for(auto&m:stab){U D=0;for(U x=B;x;x&=x-1)D|=1u<<m[__builtin_ctz(x)];all.erase(D);}bool ok=false;
  for(U C:L){++tests;U P=A|B|C;if(__builtin_popcount(P)<26)continue;++near;U H=~P;int a=__builtin_ctz(H);U span=1;for(U x=H;x;x&=x-1){int z=__builtin_ctz(x)^a;if(span>>z&1u)continue;U sp=span;for(U y=span;y;y&=y-1)sp|=1u<<(__builtin_ctz(y)^z);span=sp;}
   if(__builtin_popcount(span)<=8){if(!ok){cout<<"packing example "<<A<<" "<<B<<" "<<C<<" holes "<<H<<" near "<<near<<endl;}ok=true;}
  }
  feasible+=ok;
 }
 cout<<"classes "<<classes<<" feasible classes "<<feasible<<" tests "<<tests<<" near "<<near<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
