#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <chrono>
using namespace std;
int main(){
 long long total0=0,total=0,calls=0,original=0;
 auto t=chrono::steady_clock::now();
 for(int R=4;R<=125;R++){
  vector<long long> v(6*(504+R)+1);iota(v.begin(),v.end(),1);
  total0+=v.size();original+=v.size()*1544;
  for(int i=504;i<2048;i++){
   calls+=v.size();
   for(auto &x:v){auto g=gcd(x,(long long)i); x=g==1?x+i+R:x/g;}
   sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
  }
  total+=v.size();
  for(auto y:v)cout<<R<<" "<<y<<"\n";
 }
 cerr<<"starts "<<total0<<" unique R,y "<<total<<" calls "<<calls<<" naive "<<original<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
