#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){vector<int>L;for(int x=0;x<16;x++)if(__builtin_popcount((unsigned)x)>1)L.push_back(x);vector<U>plane;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)if((a^b)>b)plane.push_back((1ULL<<a)|(1ULL<<b)|(1ULL<<(a^b)));
 map<U,array<int,16>>keep;long long full=0,aper=0,large=0;map<int,long long>hist;
 for(int t=0;t<(1<<22);t++){
 int f[16]={},v=t;int types=1;for(int x:L){f[x]=v&3;types|=1<<f[x];v>>=2;}if(__builtin_popcount((unsigned)types)<3)continue;full++;
 int A[16];for(int x=0;x<16;x++)A[x]=x|(f[x]<<4);U D=1;int mult[64]={};for(int i=0;i<16;i++)for(int j=0;j<i;j++){int g=A[i]^A[j];D|=1ULL<<g;mult[g]++;}bool per=false;for(int g=1;g<64;g++)if(mult[g]==8)per=true;if(per)continue;aper++;
 U missing=~D;if(__builtin_popcountll(missing)<9)continue;vector<U>P;for(U x:plane)if(!(x&D))P.push_back(x);hist[P.size()]++;
 if(P.size()<6)continue;large++;if(keep.count(missing))continue;array<int,16>B;copy(A,A+16,B.begin());keep[missing]=B;
 }
 cerr<<"full "<<full<<" aperiodic "<<aper<<" with>=6 tilers "<<large<<" distinct missing "<<keep.size()<<endl;
 for(auto [n,k]:hist)cerr<<"tilers "<<n<<" count "<<k<<endl;
 long long good=0;int best=999;
 for(auto [M,A]:keep){vector<U>P;for(U p:plane)if((p&M)==p)P.push_back(p);int minint=999;
 function<void(int,int,U,vector<U>&,int)>dfs=[&](int i,int left,U Z,vector<U>&S,int e){if(e>=minint)return;if(!left){minint=e;return;}for(int j=i;j<=(int)P.size()-left;j++){int d=0;for(U x:S)d+=(x&P[j])!=0;S.push_back(P[j]);dfs(j+1,left-1,Z|P[j],S,e+d);S.pop_back();}};
 vector<U>S;dfs(0,6,0,S,0);best=min(best,minint);if(minint<=7){good++;cout<<"KEEP "<<P.size()<<" intersections "<<minint<<" ";for(int x:A)cout<<x<<",";cout<<endl;}
 }
 cerr<<"surviving missing "<<good<<" minimum intersections "<<best<<endl;
}
