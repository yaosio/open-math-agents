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
int main(int argc,char**argv){int end=argc>1?atoi(argv[1]):12;int n=6;vector<string>R(1,string(64,'\0'));for(int u=0;u<64;u++)R[0][u]=__builtin_popcount(u);Canon C;R[0]=C.canon(R[0]);if(argc>2){n=atoi(argv[2]);ifstream f("a50-rank9-relcodes-"+to_string(n)+".bin",ios::binary);R.clear();string q(64,0);while(f.read(q.data(),64))R.push_back(q);assert(!R.empty());}for(;n<end;n++){
 auto t=chrono::steady_clock::now();unordered_set<string>seen;seen.reserve(R.size()*6);long long calls=0;C.nodes=0;
 for(auto &p:R)for(int a=0;a<64;a++){
  string q=p;int mn=255;for(int u=1;u<64;u++){q[u]+=__builtin_parity(a&u);mn=min(mn,(int)q[u]);}
  if(mn<max(1,n+1-12))continue;
  calls++;seen.insert(C.canon(q));}
 R.assign(seen.begin(),seen.end());sort(R.begin(),R.end());
 cerr<<"n "<<n+1<<" classes "<<R.size()<<" candidates "<<calls<<" canonNodes "<<C.nodes<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;ofstream chk("a50-rank9-relcodes-"+to_string(n+1)+".bin",ios::binary);for(auto&p:R)chk.write(p.data(),64);
 }
 ofstream f("a50-rank9-relcodes-"+to_string(end)+".bin",ios::binary);for(auto&p:R)f.write(p.data(),64);
}
