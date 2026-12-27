// Lower bounds on n of any counterexample at width m using only the lowest
// square band, and first prime gap of length > m. Sieve verifies the prefix.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int B=argc>1?atoi(argv[1]):10000000;
 vector<bool>s(B+1,true);s[0]=s[1]=false;
 for(int i=2;1LL*i*i<=B;i++)if(s[i])for(int j=i*i;j<=B;j+=i)s[j]=false;
 int p=2,record=0;vector<int>first(2,0);
 for(int q=3;q<=B;q++)if(s[q]){
  int g=q-p;if(g>record){first.resize(g,0);for(int m=max(1,record);m<g;m++)first[m]=p+m;record=g;}p=q;
 }
 // Also terminal prefix after last prime: a window may end before B+1.
 if(B-p>=record){int g=B-p+1;first.resize(g,0);for(int m=max(1,record);m<g;m++)first[m]=p+m;record=g;}
 cout<<"sieve B="<<B<<" max recorded gap/terminal length="<<record<<"\n";
 for(int m=4;m<=record+5;m++){
  long long U=m<record?first[m]:(long long)B+1;
  // For residual s>=2, U>=2m+2. Earliest prime-free window may be outside
  // this range, so taking max yields a valid conservative lower bound.
  U=max(U,2LL*m+2);long long s0=(U-2)/m,t=(s0+1)/2;
  long long nmin=1LL*m*t*t+U;
  if(m<=25||m%10==0||m>=record-2)cout<<"m="<<m<<" Umin>="<<U<<" s>="<<s0<<" t>="<<t<<" nmin>="<<nmin<<"\n";
 }
}
