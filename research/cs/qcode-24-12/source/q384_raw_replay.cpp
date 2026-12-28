#include<bits/stdc++.h>
using namespace std;using I=__int128_t;using U=__uint128_t;
int sg(int x,int y){return __builtin_parity(x&y)?-1:1;}
int q4(int x){return ((x&1)&&(x&2))^((x&4)&&(x&8));}
vector<int>Z; I coeff[16],target[11];
struct Hash{size_t operator()(I x)const{U y=x;uint64_t a=y,b=y>>64;return a^(b*0x9e3779b97f4a7c15ULL);}};
int attainable(array<int,16>p,bool zero){
 vector<vector<int>>ds(16);for(int i=0;i<16;i++){if(i==0&&zero){if(p[i]!=4)return 0;ds[i]={4};continue;}for(int a=0;a<=2;a++)if(p[i]-a>=0&&p[i]-a<=2)ds[i].push_back(2*a-p[i]);if(ds[i].empty())return 0;}
 array<int,16>ord; iota(ord.begin(),ord.end(),0);sort(ord.begin(),ord.end(),[&](int a,int b){return ds[a].size()>ds[b].size();});vector<I>L{0},R{0};
 for(int i:ord){auto &V=L.size()<=R.size()?L:R;vector<I>N;N.reserve(V.size()*ds[i].size());for(I x:V)for(int d:ds[i])N.push_back(x+coeff[i]*d);V.swap(N);}
 unordered_set<I,Hash> H(L.begin(),L.end());int ok=0;
 for(int t=0;t<11;t++)for(I v:R)if(H.count(target[t]-v)){ok|=1<<t;break;}
 return ok;
}
array<int,6>T;int all=0,pass=0;vector<pair<array<int,6>,int>>S;
void rec(int i,int prev,int X){
 if(i==6){if(X)return;all++;array<int,16>p;for(int u=0;u<16;u++){int s=10;for(int t:T)s+=sg(u,t);if(s%4)return;p[u]=s/4;}int ok=attainable(p,true)&attainable(p,false);if(ok){pass++;for(int i=0;i<11;i++)if(ok>>i&1)S.push_back({T,i?Z[i-1]:-1});}return;}
 for(int t=prev;t<16;t++){T[i]=t;rec(i+1,t,X^t);}
}
int main(){for(int x=0;x<16;x++)if(!q4(x))Z.push_back(x);assert(Z.size()==10);for(int u=0;u<16;u++){I b=1;for(int x:Z){coeff[u]+=b*sg(u,x);b*=128;}}I b=1;for(int i=1;i<=10;i++){target[i]=4*b;b*=128;}double st=chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();rec(0,0,0);double tm=chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count()-st;cout<<"all "<<all<<" T0 survivor multisets "<<pass<<" raw full profiles "<<S.size()<<" seconds "<<tm<<endl;for(auto [t,x]:S){for(int v:t)cout<<v<<' ';cout<<x<<endl;}}
