// Structured nonlinear circle deformations z -> z+a*z^r.
// Coefficient orbit reduction by norm-one multiplication. Reject a whole
// orbit using one forbidden ratio from duplicate pair sums, not repeated
// rescans of each candidate code. Outputs all surviving representative sets.
#include <iostream>
#include <vector>
#include <numeric>
#include <set>
#include <cassert>
#include <cstdint>
using namespace std;
int m,N,P;vector<int> E,L;
void tables(){E.resize(N-1);L.assign(N,-1);int a=1;for(int i=0;i<N-1;i++){assert(a&&L[a]<0);L[a]=i;E[i]=a;a<<=1;if(a&N)a^=P;}assert(a==1);}
int mul(int a,int b){if(!a||!b)return 0;int i=L[a]+L[b];if(i>=N-1)i-=N-1;return E[i];}
int divlog(int a,int b){assert(a&&b);int i=L[a]-L[b];if(i<0)i+=N-1;return i;}
int main(){int n;cin>>n>>P;m=2*n;N=1<<m;tables();int q=1<<n,len=q+1;set<int>linear;for(int i=1,j=0;j<m;j++,i=i*2%len)linear.insert(i);
 vector<int>U(len);for(int i=0;i<len;i++)U[i]=E[i*(q-1)];
 set<int>done;
 for(int r=2;r<len;r++){
  if(linear.count(r)||done.count(r))continue;
  if(gcd(r,len)==1){for(int j=1;j<len;j++)if(j*r%len==1){done.insert(j);break;}}
  int mod=(q-1)*gcd(r-1,len);vector<unsigned char>ban(mod);int left=mod;uint64_t tests=0;
  vector<int>F(len);for(int i=0;i<len;i++)F[i]=U[i*r%len];
  vector<pair<int,int>>pairs;for(int i=0;i<len;i++)for(int j=0;j<i;j++){
   int d=U[i]^U[j],e=F[i]^F[j];pairs.push_back({d,e});
   if(e){int a=divlog(d,e)%mod;if(!ban[a]){ban[a]=1;left--;}}
  }
  for(int i=0;i<(int)pairs.size()&&left;i++)for(int j=0;j<i&&left;j++){
   int d=pairs[i].first^pairs[j].first,e=pairs[i].second^pairs[j].second;
   assert(d);tests++;
   if(e){int a=divlog(d,e)%mod;if(!ban[a]){ban[a]=1;left--;}}
  }
  cout<<"r "<<r<<" orbits "<<mod<<" tests "<<tests<<" survivors "<<left<<endl;
  for(int a=0;a<mod;a++)if(!ban[a]){
   cout<<"SIDON "<<r<<" "<<a;
   for(int i=0;i<len;i++)cout<<" "<<(U[i]^mul(E[a],F[i]));cout<<endl;
  }
 }
}
