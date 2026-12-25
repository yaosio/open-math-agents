#define main score_main
#include "score.cpp"
#undef main
using U=uint64_t;
struct Bits{vector<U>a;int n; Bits(int n=0):a((n+63)/64),n(n){};void set(int x){if(x>=0&&x<n)a[x/64]|=1ULL<<(x%64);}bool any()const{for(auto x:a)if(x)return true;return false;}void trim(){if(n%64)a.back()&=(1ULL<<(n%64))-1;}};
Bits shr(Bits const&x,int s){Bits y(x.n);int k=s/64,j=s%64;for(int i=0;i<(int)y.a.size()-k;i++){y.a[i]=x.a[i+k]>>j;if(j&&i+k+1<(int)y.a.size())y.a[i]|=x.a[i+k+1]<<(64-j);}return y;}
Bits shl(Bits const&x,int s){Bits y(x.n);int k=s/64,j=s%64;for(int i=k;i<(int)y.a.size();i++){y.a[i]=x.a[i-k]<<j;if(j&&i>k)y.a[i]|=x.a[i-k-1]>>(64-j);}y.trim();return y;}
Bits band(Bits x,Bits const&y){for(int i=0;i<(int)x.a.size();i++)x.a[i]&=y.a[i];return x;}
Bits bor(Bits x,Bits const&y){for(int i=0;i<(int)x.a.size();i++)x.a[i]|=y.a[i];return x;}
Bits runs(Bits x,int k){if(k<=1)return x;Bits cur=x;int have=1;while(have*2<=k){cur=band(cur,shr(cur,have));have*=2;if(!cur.any())return cur;}if(have<k)cur=band(cur,shr(cur,k-have));return cur;}
Bits eq(Bits const&x,Bits const&y,int l,int n){Bits e(n+1);auto X=shr(x,l),Y=shr(y,l);for(int i=0;i<(int)e.a.size();i++)e.a[i]=~((x.a[i]^X.a[i])|(y.a[i]^Y.a[i]));int m=n-l;for(int i=(m+63)/64;i<(int)e.a.size();i++)e.a[i]=0;if(m%64)e.a[m/64]&=(1ULL<<(m%64))-1;return e;}
void dirbits(string const&w,int cap,Mask&m){int n=w.size();Bits x(n+1),y(n+1);for(int g=0;g<n;g++){int c=w[g]-'0';m[g]|=1u<<c;if(c&1)x.set(g);if(c&2)y.set(g);}
 auto prev=eq(x,y,1,n);
 for(int l=2;l<=cap&&2*l<=n+1;l++){
  auto e=eq(x,y,l,n);int threshold=l/2;
  auto a=shl(runs(prev,threshold),threshold);auto b=runs(e,threshold);a=bor(a,b);
  for(int j=0;j<(int)a.a.size();j++){U z=a.a[j];while(z){int g=64*j+__builtin_ctzll(z);z&=z-1;if(g>n-l)continue;unsigned flag=1u<<(w[g+l-1]-'0');if(m[g]&flag)continue;int L=0,R=0;while(L<l-1&&g-L>0&&w[g-L-1]==w[g-L+l-2])L++;while(L+R<l-1&&g+R+l<n&&w[g+R]==w[g+R+l])R++;if(L+R>=l-1)m[g]|=flag;}}
  prev=move(e);
 }
}
Mask bitfast(string const&w,int cap){int n=w.size();Mask a(n+1),b(n+1);dirbits(w,cap,a);string v(w.rbegin(),w.rend());dirbits(v,cap,b);for(int g=0;g<=n;g++)a[g]|=b[n-g];return a;}
int main(){mt19937_64 r(176533);for(int j=0;j<2000;j++){int n=1+r()%500;auto w=gen(r,n);int cap=1+r()%n;auto a=fast(w,cap),b=bitfast(w,cap);if(a!=b){cerr<<"FAIL "<<w<<" "<<cap<<"\n";return 1;}}cout<<"2000 independent scalar equality tests passed\n";for(int n:{100,250,500,1000,2000,4000}){auto w=gen(r,n);auto t=chrono::steady_clock::now();int s=0;for(int j=0;j<20;j++)s+=score(fast(w,n));double old=chrono::duration<double>(chrono::steady_clock::now()-t).count()/20;t=chrono::steady_clock::now();int ss=0;for(int j=0;j<20;j++)ss+=score(bitfast(w,n));double now=chrono::duration<double>(chrono::steady_clock::now()-t).count()/20;cout<<n<<" score "<<ss/20<<" scalar "<<old<<" bitset "<<now<<" ratio "<<old/now<<endl;if(s!=ss)return 1;}}
