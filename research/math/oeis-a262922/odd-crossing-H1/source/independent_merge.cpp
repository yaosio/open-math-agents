#include <iostream>
#include <set>
#include <numeric>
#include <chrono>
#include <algorithm>
using namespace std;
int main(){
 long long calls=0,states=0;
 auto t=chrono::steady_clock::now();
 for(int R=4;R<=125;R++){
  set<long long> out;
  for(long long x=1;x<=6*(504+R)+1;x++){
   long long y=x;
   for(int i=504;i<2048;i++){
    long long g=gcd(y,(long long)i);y=g==1?y+i+R:y/g;
   }
   calls+=1544;out.insert(y);
  }
  for(auto y:out)cout<<R<<" "<<y<<"\n";
  states+=out.size();
 }
 cerr<<"independent original histories "<<calls<<" output "<<states<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
