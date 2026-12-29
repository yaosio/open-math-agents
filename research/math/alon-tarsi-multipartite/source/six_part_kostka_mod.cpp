#include <bits/stdc++.h>
using namespace std;using ull=uint64_t;using ll=long long;
int k,N,d,mod,bs;
unordered_map<ull,int> kmemo[7],memo;
int K(int m,const array<int,6>& l);
void mu(int m,const array<int,6>& l,array<int,6>& a,int j,int rem,int& z){
 if(j==m-1){if(rem==0)z=(z+K(m-1,a))%mod;return;}
 int lo=0,hi=0;for(int i=j+1;i<m-1;i++){lo+=l[i+1];hi+=l[i];}
 for(int v=max(l[j+1],rem-hi);v<=min(l[j],rem-lo);++v){a[j]=v;mu(m,l,a,j+1,rem-v,z);}
}
int K(int m,const array<int,6>& l){
 if(m==1)return l[0]==d;
 if(m==2)return l[1]<=d&&d<=l[0];
 if(m==3){int a=max({l[1],2*d-l[1],d}),b=min(l[0],2*d-l[2]);return max(0,b-a+1)%mod;}
 ull code=0;for(int i=0;i<m;i++)code|=ull(l[i])<<(6*i);
 auto it=kmemo[m].find(code);if(it!=kmemo[m].end())return it->second;
 array<int,6> a{};int z=0;mu(m,l,a,0,(m-1)*d,z);kmemo[m][code]=z;return z;
}
struct Block{ull mask;int w;};vector<Block> by[64];int num=0;
void gen(array<int,6>& e,int j,int b,int rem){
 if(j==bs-1){if(rem<b||rem>=N)return;e[j]=rem;array<int,6> l{};
  ull M=0;for(int i=0;i<bs;++i){l[i]=e[bs-1-i]-(bs-1-i);M|=1ULL<<e[i];}
  int w=K(bs,l);if(!w)return;++num;for(int i=0;i<bs;i++)by[e[i]].push_back({M,w});return;
 }
 for(int v=b;v<=N-(bs-j);v++){
  int n=bs-j-1,minsum=n*v+n*(n+1)/2,maxsum=n*(2*N-n-1)/2;
  if(rem-v<minsum)break;if(rem-v>maxsum)continue;e[j]=v;gen(e,j+1,v+1,rem-v);
 }
}
int run(ull M){
 if(!M)return 1%mod;
 auto j=memo.find(M);if(j!=memo.end())return j->second;
 int i=__builtin_ctzll(M);ll z=0;
 for(auto b:by[i])if((b.mask&M)==b.mask){
  ull B=b.mask;int parity=(bs*(bs-1)/2)&1;
  while(B){int v=__builtin_ctzll(B);B&=B-1;parity^=(__builtin_popcountll(M&((1ULL<<v)-1))&1);}
  int w=run(M^b.mask);z+=(parity?-1LL:1LL)*b.w*w;z%=mod;
 }
 int ans=(z+mod)%mod;memo.emplace(M,ans);return ans;
}
int main(int argc,char**argv){k=stoi(argv[1]);bs=stoi(argv[2]);mod=stoi(argv[3]);N=bs*k;d=(k-1)*bs/2;if(N>=64||bs>6||bs%2)return 1;array<int,6> e{};auto t=chrono::steady_clock::now();gen(e,0,0,bs*(N-1)/2);
 cerr<<"blocks="<<num<<" gen seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;t=chrono::steady_clock::now();
 int r=run((1ULL<<N)-1);cout<<"k="<<k<<" n="<<bs<<" mod="<<mod<<" D="<<r<<" blocks="<<num<<" states="<<memo.size()<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
