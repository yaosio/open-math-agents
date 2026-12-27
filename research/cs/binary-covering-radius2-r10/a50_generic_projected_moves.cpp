#include<bits/stdc++.h>
using namespace std;
using U=uint64_t;
int P[50],c[1024],dv[1024],touch[1024],M,dim,need;
int pen(int d,int v){return max(0,need-(d==0)-v);}
int main(int argc,char**argv){dim=atoi(argv[1]);M=1<<dim;need=1<<(10-dim);int maxdef=atoi(argv[2]);set<array<int,50>>seen,in;long long moves=0,pass=0,walsh=0;int id=0;
while(cin>>P[0]){for(int i=1;i<50;i++)cin>>P[i];array<int,50>A;copy(P,P+50,A.begin());sort(A.begin(),A.end());if(!in.insert(A).second)continue;fill(c,c+M,0);for(int i=0;i<50;i++)for(int j=0;j<i;j++)c[P[i]^P[j]]++;
int base=0;for(int d=0;d<M;d++)base+=pen(d,c[d]);if(base>maxdef)continue;
int W[1024];for(int u=1;u<M;u++){int v=0;for(int p:P)v+=__builtin_parity(u&p)?-1:1;W[u]=v;}
for(int i=0;i<50;i++){if(i&&P[i]==P[i-1])continue;int a=P[i];for(int j=0;j<50;j++)if(j!=i)c[a^P[j]]--;int s=0;for(int d=0;d<M;d++)s+=pen(d,c[d]);
for(int p=0;p<M;p++){if(p==a)continue;moves++;int t=0;for(int j=0;j<50;j++)if(j!=i){int d=p^P[j];if(c[d]<need-(d==0))t++;c[d]++;}
bool good=s==t;
for(int j=0;j<50;j++)if(j!=i)c[p^P[j]]--;
if(!good)continue;pass++;
for(int u=1;u<M;u++){int w=W[u];if(__builtin_parity(u&(p^a)))w+=__builtin_parity(u&a)?2:-2;if(abs(w)>18){good=false;break;}}
if(!good)continue;walsh++;
copy(P,P+50,A.begin());A[i]=p;sort(A.begin(),A.end());if(seen.insert(A).second){for(int x:A)cout<<x<<" ";cout<<"\n";}
}
for(int j=0;j<50;j++)if(j!=i)c[a^P[j]]++;}
id++;}
cerr<<"inputs "<<id<<" moves "<<moves<<" cover "<<pass<<" walsh "<<walsh<<" unique "<<seen.size()<<"\n";
}
