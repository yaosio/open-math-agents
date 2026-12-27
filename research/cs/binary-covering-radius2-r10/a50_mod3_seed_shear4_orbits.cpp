#include<bits/stdc++.h>
using namespace std;using Q=array<uint16_t,64>;vector<array<uint16_t,1024>> maps;set<Q>rem;long long reps=0,removed=0;
int main(){int n;cin>>n;maps.resize(n);for(auto &M:maps){int c[10];for(int &x:c)cin>>x;for(int i=1;i<1024;i++)M[i]=M[i&(i-1)]^c[__builtin_ctz(i)];}
 cin>>n;for(int i=0;i<n;i++){Q q;for(auto &x:q)cin>>x;rem.insert(q);}assert(rem.size()==n);
 while(rem.size()){
  Q q=*rem.begin();int num=0;for(const auto&M:maps){Q r;for(int i=0;i<64;i++)r[i]=M[q[i]];sort(r.begin(),r.end());num+=rem.erase(r);}assert(num);removed+=num;reps++;cout<<num;for(int x:q)cout<<" "<<x;cout<<'\n';}
 cerr<<"full group representatives "<<reps<<" total "<<removed<<endl;
}
