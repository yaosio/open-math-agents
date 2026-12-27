// Conditional on universal m19 cap25, plus proved m17 cap22,m15 cap19,m13 cap16.
// Delete low-degree vertices to obtain impossible induced smaller graph.
#include <bits/stdc++.h>
using namespace std;using U=uint32_t;U A[21],low,full=(1u<<21)-1;int deg[21],stamp[1<<21],token=0;long long nodes=0;U witness;
bool dense(U S,U frontier,int root,int edges,int l){if(stamp[S]==token)return false;stamp[S]=token;nodes++;int k=__builtin_popcount(S);if(k==6&&l>=3&&edges+l>=9){witness=S;return true;}if(k==8){if(l>=3&&edges+l>=12){witness=S;return true;}return false;} // k6 lost<=9, k8 lost<=12
 if(l+min(8-k,__builtin_popcount(low&~S))<3)return false;
 for(U w=frontier&~S&~((1u<<(root+1))-1);w;w&=w-1){int i=__builtin_ctz(w);U b=1u<<i;if(dense(S|b,(frontier|A[i])&~(S|b),root,edges+__builtin_popcount(A[i]&S),l+bool(low&b)))return true;}return false;}
int main(int argc,char**argv){ifstream f(argv[1]);ofstream o(argv[2]),cert(argv[3]);string s;long long cnt[5]={};auto t=chrono::steady_clock::now();while(f>>s){cnt[0]++;fill(A,A+21,0);int z=0;for(int j=1;j<21;j++)for(int i=0;i<j;i++,z++)if((s[1+z/6]-63)>>(5-z%6)&1){A[i]|=1u<<j;A[j]|=1u<<i;}low=0;bool fail=false;for(int i=0;i<21;i++){deg[i]=__builtin_popcount(A[i]);if(deg[i]<2)fail=true;if(deg[i]==2)low|=1u<<i;}if(fail){for(int i=0;i<21;i++)if(deg[i]<2){int j=A[i]?__builtin_ctz(A[i]):(i==0?1:0);witness=(1u<<i)|(1u<<j);break;}cert<<cnt[0]-1<<" "<<witness<<"\n";continue;}for(int i=0;i<21;i++)if(deg[i]==2&&(A[i]&low)){fail=true;witness=(1u<<i)|((A[i]&low)&-(A[i]&low));}if(fail){cert<<cnt[0]-1<<" "<<witness<<"\n";continue;}cnt[1]++;
 for(int i=0;i<21;i++)if(deg[i]==3&&__builtin_popcount(A[i]&low)>=3){fail=true;witness=(1u<<i)|A[i];}if(fail){cert<<cnt[0]-1<<" "<<witness<<"\n";continue;}cnt[2]++;
 for(int i=0;i<21;i++)if(deg[i]==3&&__builtin_popcount(A[i]&low)==2)for(U w=A[i]&~low;w;w&=w-1)if(__builtin_popcount(A[__builtin_ctz(w)]&low)==2){int j=__builtin_ctz(w);fail=true;witness=(1u<<i)|(1u<<j)|(A[i]&low)|(A[j]&low);}if(fail){cert<<cnt[0]-1<<" "<<witness<<"\n";continue;}cnt[3]++;
 token++;for(int i=0;i<21&&!fail;i++)fail=dense(1u<<i,A[i],i,0,!!(low>>i&1));if(fail){cert<<cnt[0]-1<<" "<<witness<<"\n";continue;}cnt[4]++;o<<s<<"\n";}
 cout<<"counts ";for(auto x:cnt)cout<<x<<" ";cout<<"nodes "<<nodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}

