// For Q=0 and full-seven cubic residual nonzero: exact sparse cubic supports
// whose four-shadow <=10, all signs and all 7 linear coefficients. Lower bound
// 2F7+F4 >=12 * nonzero conjugate sign pairs +6*four-shadow size.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;struct P{U a,b;};P sum(P a,P b){U z=~(a.a|a.b),w=~(b.a|b.b);return{(a.a&w)|(z&b.a)|(a.b&b.b),(a.b&w)|(z&b.b)|(a.a&b.a)};}P neg(P a){return{a.b,a.a};}
vector<P>L,C,lin;vector<int>sh,chosen;int best=999,minpairs=999;uint64_t supports=0,patterns=0;long long by[8]={};
void genlin(int i,P p){if(i==7){lin.push_back(p);return;}genlin(i+1,p);genlin(i+1,sum(p,L[i]));genlin(i+1,sum(p,neg(L[i])));}
void eval(int i,P p,int shadow){if(i==(int)chosen.size()){patterns++;int n=64;for(auto l:lin){auto z=sum(p,l);n=min(n,__builtin_popcountll(z.a|z.b));}minpairs=min(minpairs,n);best=min(best,12*n+6*__builtin_popcountll((U)shadow));return;}eval(i+1,sum(p,C[chosen[i]]),shadow);eval(i+1,sum(p,neg(C[chosen[i]])),shadow);}
// 35 four-supports need U not int.
void dfs(int at,U mask){for(int i=at;i<35;i++){U m=mask|((U)(uint32_t)sh[2*i]|((U)(uint32_t)sh[2*i+1]<<32));int n=__builtin_popcountll(m);if(n>15)continue;chosen.push_back(i);supports++;by[chosen.size()]++; // evaluate with shadow count via synthetic low-bit mask
 eval(0,{0,0},(1<<n)-1);dfs(i+1,m);chosen.pop_back();}}
int main(){vector<int>T,Q;for(int m=0;m<128;m++){int w=__builtin_popcount(m);if(w==3)T.push_back(m);if(w==4)Q.push_back(m);}for(int i=0;i<7;i++){P z{};for(int s=0;s<64;s++)if((s<<1)>>i&1)z.b|=1ull<<s;else z.a|=1ull<<s;L.push_back(z);}for(int t:T){P z{};for(int s=0;s<64;s++)if(__builtin_popcount((s<<1)&t)%2)z.b|=1ull<<s;else z.a|=1ull<<s;C.push_back(z);U m=0;for(int j=0;j<35;j++)if((t&Q[j])==t)m|=1ull<<j;sh.push_back((uint32_t)m);sh.push_back((uint32_t)(m>>32));}genlin(0,{0,0});assert(lin.size()==2187);dfs(0,0);cout<<"supports "<<supports<<" signed "<<patterns<<" min pairs "<<minpairs<<" min weighted "<<best<<"\n";for(int i=1;i<8;i++)cout<<i<<" "<<by[i]<<"\n";}
