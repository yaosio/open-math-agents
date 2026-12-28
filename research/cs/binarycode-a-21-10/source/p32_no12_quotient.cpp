// All p32 no-d12 q10..12 shapes have D odd and q(row)=degree+1.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;constexpr U ALL=(1u<<23)-1,FIRST=(1u<<22)-1;U A[23],K[22],deg,qm;int parity(U x){return __builtin_parity(x);}
int bil(U x,U y){int r=0;for(;x;x&=x-1)r^=parity(K[__builtin_ctz(x)]&y);return r;}
int q(U x){int r=parity(x&qm);for(;x;x&=x-1){int i=__builtin_ctz(x);r^=parity(K[i]&(x^(1u<<i)));}return r;}
pair<int,int> decomp(vector<U>&rad){vector<U>b;for(int i=0;i<22;i++)b.push_back(1u<<i);int r=0,af=0;while(1){int i=-1,j=-1;for(int u=0;u<(int)b.size()&&i<0;u++)for(int v=u+1;v<(int)b.size();v++)if(bil(b[u],b[v])){i=u;j=v;break;}if(i<0){rad=b;return {r,af};}U x=b[i],y=b[j];af^=q(x)&q(y);vector<U>next;for(int u=0;u<(int)b.size();u++)if(u!=i&&u!=j){U z=b[u];if(bil(z,y))z^=x;if(bil(z,x))z^=y;next.push_back(z);}b.swap(next);r+=2;}}
bool impossible(U s){if(parity(s))s^=ALL;int k=__builtin_popcount(s),e=0;for(U b=s;b;b&=b-1)e+=__builtin_popcount(A[__builtin_ctz(b)]&s);e/=2;if(k==2||5*k*(k-1)+6*e>21*(k*k/4-(k/2%2)))return true;if(!parity(s&deg)&&k&&e<=3&&(e%2))return true;return false;}
int main(int argc,char**argv){ifstream f(argv[1]);ofstream o(argv[2]);string l;long long n=0,keep=0,rankpass=0;map<int,long long>hist,kept;auto st=chrono::steady_clock::now();while(f>>l){fill(A,A+23,0);int k=0;for(int j=1;j<23;j++)for(int i=0;i<j;i++,k++)if((l[1+k/6]-63)>>(5-k%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}deg=0;for(int i=0;i<23;i++)deg|=parity(A[i])<<i;qm=(~deg)&FIRST;for(int i=0;i<22;i++){K[i]=0;for(int j=0;j<22;j++)if(i!=j&&(1^((deg>>i)&1)^((deg>>j)&1)^((A[i]>>j)&1)))K[i]|=1u<<j;}
vector<U>rad;auto[r,af]=decomp(rad);hist[r]++;int qr=0;for(int i=0;i<(int)rad.size();i++)if(q(rad[i]))qr|=1<<i;bool good=false;
if(r<=20&&!(r==20&&(!af||qr))){rankpass++;if(r<=16)good=true;else{int s=rad.size();vector<int>bad;for(int b=1;b<(1<<s);b++){U x=0;for(int i=0;i<s;i++)if(b>>i&1)x^=rad[i];if(impossible(x))bad.push_back(b);}
for(int h=0;h<(r==20?1:(1<<s));h++){if(qr&&h!=qr)continue;if(h&&!af&&!qr)continue;bool yes=true;for(int b:bad)if(!parity(h&b)){yes=false;break;}if(yes){good=true;break;}}
}}
if(good){keep++;kept[r]++;o<<l<<"\n";}n++;if(n%1000000==0)cerr<<n<<" rank-pass "<<rankpass<<" keep "<<keep<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
cout<<"graphs "<<n<<" rank-pass "<<rankpass<<" keep "<<keep<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";for(auto[r,c]:hist)cout<<"rank "<<r<<" count "<<c<<" keep "<<kept[r]<<"\n";}
