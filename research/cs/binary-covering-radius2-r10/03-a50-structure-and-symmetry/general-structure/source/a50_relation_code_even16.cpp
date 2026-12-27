#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Canon{
 array<uint8_t,64>w,best,cur;int S[64];bool have=false;long long nodes=0;
 void rec(int k,U span){
  nodes++;int n=1<<k;if(have&&memcmp(cur.data(),best.data(),n)>0)return;
  if(k==6){if(!have||cur<best)best=cur;have=true;return;}
  array<uint8_t,32>bt{},q{};vector<int> vs;
  for(U z=~span;z;z&=z-1){int v=__builtin_ctzll(z);
   for(int i=0;i<n;i++)q[i]=w[v^S[i]];
   int c=vs.empty()?-1:memcmp(q.data(),bt.data(),n);
   if(c<0){copy(q.begin(),q.begin()+n,bt.begin());vs.clear();vs.push_back(v);}
   else if(c==0)vs.push_back(v);
  }
  copy(bt.begin(),bt.begin()+n,cur.begin()+n);
  if(have&&memcmp(cur.data(),best.data(),2*n)>0)return;
  if(k==5){if(!have||cur<best)best=cur;have=true;return;}
  for(int v:vs){U ns=span;for(int i=0;i<n;i++){int x=v^S[i];S[n+i]=x;ns|=1ULL<<x;}rec(k+1,ns);}
 }
 string canon(const string&K){for(int i=0;i<64;i++)w[i]=K[i];S[0]=0;cur[0]=0;have=false;rec(0,1);return string((char*)best.data(),64);}
};
int main(){ifstream f("a50-rank9-relcodes-14.bin",ios::binary);string p(64,0);Canon C;unordered_set<string>seen;long long calls=0,pass=0,rows=0;auto t=chrono::steady_clock::now();
 while(f.read(p.data(),64)){rows++;int a=0;for(int i=0;i<6;i++)a|=(p[1<<i]&1)<<i;
 for(int b=0;b<64;b++){int c=b^a;if(b>c)continue;calls++;string q=p;int mn=255;
 for(int u=1;u<64;u++){q[u]+=__builtin_parity(b&u)+__builtin_parity(c&u);mn=min(mn,(int)q[u]);}
 if(mn<4)continue;
 pass++;seen.insert(C.canon(q));}
 if(rows%10000==0)cerr<<"rows "<<rows<<" pass "<<pass<<" classes "<<seen.size()<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
 vector<string>R(seen.begin(),seen.end());sort(R.begin(),R.end());ofstream out("a50-rank9-relcodes-16.bin",ios::binary);for(auto&p:R)out.write(p.data(),64);cerr<<"FINAL "<<rows<<" candidates "<<calls<<" pass "<<pass<<" classes "<<R.size()<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
