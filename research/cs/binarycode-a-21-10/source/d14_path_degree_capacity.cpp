// Distance14 forbidden for any d16 path length2 or4; for a length3
// path unless both internal vertices degree2, by agreement-set overlap.
// Count a safe superset using all shortest-path neighborhoods <=4
// and allowing any double-low internal path endpoints.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;
int main(int argc,char**argv){ifstream f(argv[1]);ofstream o(argv[2]);string g;long long n=0,keep=0;map<int,long long>hist;auto st=chrono::steady_clock::now();while(f>>g){int m=g[0]-63;U A[32]={},ALL=(1u<<m)-1,low=0;int p=0;for(int j=1;j<m;j++)for(int i=0;i<j;i++,p++)if((g[1+p/6]-63)>>(5-p%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}for(int i=0;i<m;i++)if(__builtin_popcount(A[i])==2)low|=1u<<i;U N2[32],N4[32],special[32]={};for(int i=0;i<m;i++){N2[i]=A[i]|(1u<<i);for(U b=A[i];b;b&=b-1)N2[i]|=A[__builtin_ctz(b)];}for(int i=0;i<m;i++){N4[i]=N2[i];for(U b=N2[i];b;b&=b-1)N4[i]|=N2[__builtin_ctz(b)];}
for(U b=low;b;b&=b-1){int i=__builtin_ctz(b);for(U a=A[i]&low&~((1u<<(i+1))-1);a;a&=a-1){int j=__builtin_ctz(a),x=__builtin_ctz(A[i]^(1u<<j)),y=__builtin_ctz(A[j]^(1u<<i));special[x]|=1u<<y;special[y]|=1u<<x;}}
int cap=0;for(int i=0;i<m;i++){int deg=__builtin_popcount(A[i]);int caps[]={15,10,6,3,0};cap+=min(caps[deg],__builtin_popcount(ALL&~N4[i]));}cap/=2;hist[cap]++;if(cap>=atoi(argv[3])){keep++;o<<g<<"\n";}n++;if(n%1000000==0)cerr<<n<<" keep "<<keep<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";}
cout<<"graphs "<<n<<" keep "<<keep<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";for(auto[k,v]:hist)cout<<k<<" "<<v<<"\n";}
