#include <cstdio>
#include <vector>
#include <numeric>
#include <map>
using namespace std;
int main(){constexpr int N=5000000;vector<int>s(N+1);for(int d=1;d<=N;d++)for(int n=d;n<=N;n+=d)s[n]+=d;map<pair<int,int>,int>best;for(int n=1;n<=N;n++){int den=n/gcd(n,s[n]);if(den>128)continue;int x=s[n],p=2;for(;p*(long long)p<=x;p++){if(x%p)continue;int e=0;while(x%p==0){x/=p;e++;}if(p>=13&&e==1&&n%p&&(!best.count({p,den})))best[{p,den}]=n;}if(x>=13&&n%x&&!best.count({x,den}))best[{x,den}]=n;}for(auto &[k,n]:best)printf("%d %d %d %d\n",k.first,k.second,n,s[n]);}
