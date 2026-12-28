#define main original_main
#include "projected_free.cpp"
#undef main
struct Packed{U q;int l;bool operator==(const Packed&b)const{return q==b.q&&l==b.l;}};
struct PHash{size_t operator()(const Packed&x)const{return (uint64_t)x.q*0x9e3779b97f4a7c15ULL^((uint64_t)(x.q>>64)*0xc2b2ae3d27d4eb4fULL)^x.l*332319;}};
U revq(U x,int len){U y=0;while(len--){y=(y<<2)|(x&3);x>>=2;}return y;}
struct M {
 string w;
 int n,cut;
 vector<array<int,4>> next;
 unordered_set<Key,Hash> seen;
 unordered_set<Packed,PHash> meet;
 bool rev=false;
 uint64_t nodes=0;
 void init(string x){w=x;n=w.size();next.resize(n+1);next[n].fill(n);for(int i=n-1;i>=0;i--){next[i]=next[i+1];next[i][w[i]-'0']=i;}}
 bool fit(U q,int len,int pos){while(len--){if(pos>=n)return false;pos=next[pos][q&3]+1;q>>=2;}return pos<=n;}
 bool go(int i,U q,int len){
  nodes++;
  if(len>n-i||!fit(q,len,i))return false;
  if(i==cut) {if(rev)return meet.count({revq(q,len),len});meet.insert({q,len});return false;}
  Key key{q,i,len};if(seen.count(key))return false;
  auto a=w[i]-'0';
  if(len&&(q&3)==a&&go(i+1,q>>2,len-1))return true;
  if(go(i+1,q|(U(a)<<(2*len)),len+1))return true;
  seen.insert(key);return false;
 }
 bool test(string x){meet.clear();seen.clear();rev=false;init(x);cut=n/2;go(0,0,0);if(meet.empty())return false;reverse(x.begin(),x.end());init(x);cut=n-cut;seen.clear();rev=true;return go(0,0,0);}
};
bool base(const string&w){unordered_set<Key,Hash>S;return rec(w,0,w.size(),0,0,S);}
int main(int argc,char**argv){
 mt19937 rng(42);M m;vector<string> W;
 // actual near and free examples; test all even parity factors of each
 for(int t=1;t<argc;t++){string x=argv[t];for(int j=2;j<=int(x.size());j++)for(int i=0;i<j;i++){int p=0;for(int k=i;k<j;k++)p^=1<<(x[k]-'0');if(!p)W.push_back(x.substr(i,j-i));}}
 // random no-aa even-Parikh factors near n<=64
 for(int i=0;i<10000;i++){int n=2+(rng()%32)*2;string w;int p=0;for(int j=0;j<n;j++){int a=rng()%4;while(j&&a==w.back()-'0')a=rng()%4;w+='0'+a;p^=1<<a;}if(!p)W.push_back(w);}
 using C=chrono::steady_clock;auto t=C::now();vector<char> out;for(auto&w:W)out.push_back(base(w));double a=chrono::duration<double>(C::now()-t).count();t=C::now();int i=0;for(auto&w:W){bool z=m.test(w);if(z!=out[i]){cerr<<"MISMATCH "<<w<<endl;return 1;}i++;}double b=chrono::duration<double>(C::now()-t).count();cout<<W.size()<<" cases same; baseline "<<a<<" s, MITM "<<b<<" s, nodes "<<m.nodes<<endl;
}
