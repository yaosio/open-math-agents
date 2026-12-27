#include<bits/stdc++.h>
using namespace std;using P=array<uint16_t,10>;using U=__uint128_t;struct H{size_t operator()(U x)const{return uint64_t(x)*0x9e3779b97f4a7c15ULL^(uint64_t(x>>64)*0xbf58476d1ce4e5b9ULL);}};
U encode(P p){sort(p.begin(),p.end());U x=0;for(int i=0;i<10;i++)x|=U(p[i])<<(10*i);return x;}
P decode(U x){P p;for(int i=0;i<10;i++)p[i]=(x>>(10*i))&1023;return p;}
int main(){for(int a:{6,10}){string f=a==6?"a50-t10-rank9-U1-g6.out":"a50-t10-rank9-U1-rev-g10.out";string r=a==6?f:"a50-t10-rank9-U1-ordered-g10.out";unordered_set<U,H>S;P p;ifstream in(f);while(in>>p[0]){for(int i=1;i<10;i++)in>>p[i];assert(S.insert(encode(p)).second);}size_t n=S.size();ifstream reps(r);ofstream o("a50-t10-rank9-U1-orbits-g"+to_string(a)+".out");long long cnt=0,total=0;while(reps>>p[0]){for(int i=1;i<10;i++)reps>>p[i];U x=encode(p);if(!S.erase(x))continue;vector<U>Q={x};for(int h=0;h<(int)Q.size();h++){auto q=decode(Q[h]);for(int k=0;k<9;k++)if(k+1!=a){P v=q;for(auto&z:v)if(((z>>k)&1)!=((z>>(k+1))&1))z^=3<<k;U t=encode(v);if(S.erase(t))Q.push_back(t);}}
cnt++;total+=Q.size();auto v=decode(x);for(int u:v)o<<u<<" ";o<<Q.size()<<endl;
}assert(S.empty()&&total==n);cout<<"PASS "<<a<<" labeled "<<n<<" orbits "<<cnt<<endl;}}
