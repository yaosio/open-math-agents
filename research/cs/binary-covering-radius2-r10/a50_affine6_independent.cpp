#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int main(){
 vector<int>L;for(int x=0;x<16;x++)if(__builtin_popcount((unsigned)x)>1)L.push_back(x);
 set<U>masks;long long norm=0,aper=0,keep=0;
 vector<U>planes;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)if((a^b)>b)planes.push_back((1ULL<<a)|(1ULL<<b)|(1ULL<<(a^b)));
 for(int t=0;t<(1<<22);t++){
 int f[16]={};int v=t,k=1;for(int x:L){f[x]=v&3;k|=1<<f[x];v>>=2;}if(__builtin_popcount((unsigned)k)<3)continue;norm++;
 U missing=~1ULL;bool period=false;for(int d=1;d<16;d++){int val=0;for(int x=0;x<16;x++)val|=1<<(f[x]^f[x^d]);if(__builtin_popcount((unsigned)val)==1){period=true;break;}for(int z=0;z<4;z++)if(val>>z&1)missing&=~(1ULL<<(d+16*z));}
 if(period)continue;aper++;int n=0;for(U p:planes)n+=(p&missing)==p;if(n<6)continue;keep++;masks.insert(missing);
 }
 long long nodes=0,leaves=0;
 for(U missing:masks){vector<U>P;for(U p:planes)if((p&missing)==p)P.push_back(p);int n=P.size(),s[6];bool ok=false;
 // order y labels independently: 0, 2, 4, 1, 3, 5.
 int Y[6]={0,2,4,1,3,5};
 function<void(int,int,int)>dfs=[&](int k,int used,int mask){nodes++;if(k==6){leaves++;ok=true;return;}
 for(int i=0;i<n;i++)if(!(used>>i&1)){int usedd=mask;bool good=true;for(int j=0;j<k;j++)if(P[i]&P[s[j]]){int d=Y[k]^Y[j];if(usedd>>d&1){good=false;break;}usedd|=1<<d;}if(good){s[k]=i;dfs(k+1,used|1<<i,usedd);}}
 };
 dfs(0,0,0);if(ok){cerr<<"unexpected survivor"<<endl;return 1;}
 }
 cout<<"full "<<norm<<" aperiodic "<<aper<<" >=6 "<<keep<<" unique masks "<<masks.size()<<" nodes "<<nodes<<" leaves "<<leaves<<endl;
}
