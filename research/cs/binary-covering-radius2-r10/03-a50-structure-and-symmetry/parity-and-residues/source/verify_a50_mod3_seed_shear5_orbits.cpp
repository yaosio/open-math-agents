#include<bits/stdc++.h>
using namespace std;using Q=array<uint16_t,32>;struct F{vector<int>xs;vector<bool>seen;};vector<array<uint16_t,1024>>P,C;map<Q,F>full;long long covered_count=0;
int main(){int n;cin>>n;P.resize(n);C.resize(n);for(int i=0;i<n;i++){for(auto &x:P[i])cin>>x;for(auto &x:C[i])cin>>x;}
 int m;cin>>m;for(int i=0;i<m;i++){int t;cin>>t;Q q;for(auto &x:q)cin>>x;F f;f.xs.resize(t);for(int &x:f.xs)cin>>x;f.seen.resize(t);full.emplace(q,move(f));}
 cin>>m;for(int i=0;i<m;i++){int t;cin>>t;Q q;for(auto &x:q)cin>>x;for(int j=0;j<t;j++){int x;cin>>x;auto it=full.find(q);assert(it!=full.end());auto pos=find(it->second.xs.begin(),it->second.xs.end(),x)-it->second.xs.begin();assert(pos<(int)it->second.xs.size());if(it->second.seen[pos])continue;
 vector<pair<map<Q,F>::iterator,int>>queue={{it,pos}};it->second.seen[pos]=1;covered_count++;
 for(size_t k=0;k<queue.size();k++){auto [a,z]=queue[k];for(int h=0;h<n;h++){
  Q r;for(int j=0;j<32;j++)r[j]=P[h][a->first[j]];sort(r.begin(),r.end());auto b=full.find(r);assert(b!=full.end());int v=C[h][a->second.xs[z]],idx=-1;
  for(int l=0;l<(int)b->second.xs.size();l++){int d=v^b->second.xs[l];bool ok=true;for(int w:r)if(__builtin_parity(d&(w^r[0]))){ok=false;break;}if(ok){assert(idx<0);idx=l;}}
  assert(idx>=0);if(!b->second.seen[idx]){b->second.seen[idx]=1;queue.push_back({b,idx});covered_count++;}
 }}
 }}
 for(auto &[q,f]:full)for(bool v:f.seen)assert(v);cout<<"PASS explicit shear orbit expansion "<<covered_count<<" modes in "<<full.size()<<" flats"<<endl;
}
