// Universal p33 deletion cuts, after core/mark and saturation rank cuts.
// Any found subset witness directly checked by independent edge count.
#include<bits/stdc++.h>
using namespace std;using U=uint32_t;U A[23],low,witness;int seen[1<<23],token=0;long long nodes=0;
bool dfs(U S,U f,int root,int k,int e,int l){if(seen[S]==token)return false;seen[S]=token;nodes++;
if((k==4&&e+l>=5)||(k==6&&e+l>=8)||(k==8&&e+l>=11)||(k==10&&e+l>=14)){witness=S;return true;}
if(k==10)return false;
for(U w=f&~S&~((1u<<(root+1))-1);w;w&=w-1){int i=__builtin_ctz(w);U b=1u<<i;if(dfs(S|b,(f|A[i])&~(S|b),root,k+1,e+__builtin_popcount(A[i]&S),l+bool(b&low)))return true;}
return false;}
int main(int argc,char**argv){ifstream f(argv[1]);ofstream o(argv[2]),c(argv[3]);string g;long long n=0,pass=0;map<int,long long>counts;auto st=chrono::steady_clock::now();while(f>>g){fill(A,A+23,0);int p=0;for(int j=1;j<23;j++)for(int i=0;i<j;i++,p++)if((g[1+p/6]-63)>>(5-p%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}low=0;for(int i=0;i<23;i++)if(__builtin_popcount(A[i])==2)low|=1u<<i;assert(__builtin_popcount(low)==3);++token;bool no=false;
for(int i=0;i<23&&!no;i++)no=dfs(1u<<i,A[i],i,1,0,!!(low>>i&1));
if(no){c<<n<<" "<<witness<<'\n';counts[__builtin_popcount(witness)]++;}else{pass++;o<<g<<'\n';}n++;}
cout<<"graphs "<<n<<" keep "<<pass<<" nodes "<<nodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<"\n";for(auto[k,v]:counts)cout<<"cut "<<k<<" count "<<v<<"\n";}
