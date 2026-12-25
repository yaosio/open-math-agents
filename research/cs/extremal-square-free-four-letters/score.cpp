#include <bits/stdc++.h>
using namespace std;
using Mask=vector<unsigned>;
bool sf(string const&w){int n=w.size();for(int l=1;2*l<=n;l++){int run=0;for(int j=0;j+l<n;j++){run=w[j]==w[j+l]?run+1:0;if(run>=l)return false;}}return true;}
Mask slow(const string&w,int cap){int n=w.size();Mask m(n+1);for(int g=0;g<=n;g++)for(int c=0;c<4;c++){string t=w; t.insert(t.begin()+g,'0'+c); for(int l=1;l<=cap&&2*l<=n+1;l++){bool b=false;for(int a=max(0,g-2*l+1);a<=g&&a+2*l<=n+1;a++){if(t.compare(a,l,t,a+l,l)==0){m[g]|=1u<<c;b=true;break;}}if(b)break;}}return m;}
// Exact sign-positive obstruction at g: compare the left pieces at distance l-1
// and right pieces at distance l. Insertion letter is w[g+l-1]. Require L+R >= l-1.
// Sign-negative obtained by reversal. Adjacent equal letters are period 1.
void direction(const string&w,int cap,Mask&m){int n=w.size();vector<int>L(n+1),R(n+1);for(int g=0;g<n;g++)m[g]|=1u<<(w[g]-'0');
 for(int l=2;l<=cap&&2*l<=n+1;l++){
  L[0]=0;for(int g=1;g+l-2<n;g++)L[g]=w[g-1]==w[g+l-2]?L[g-1]+1:0;
  R[n-l]=0;for(int g=n-l-1;g>=0;g--)R[g]=w[g]==w[g+l]?R[g+1]+1:0;
  for(int g=0;g<=n-l;g++)if(L[g]+R[g]>=l-1)m[g]|=1u<<(w[g+l-1]-'0');
 }
}
Mask fast(string const&w,int cap){int n=w.size();Mask a(n+1),b(n+1);direction(w,cap,a);string r(w.rbegin(),w.rend());direction(r,cap,b);for(int i=0;i<=n;i++)a[i]|=b[n-i];return a;}
int score(Mask const&m){int s=0;for(auto x:m)s+=4-__builtin_popcount(x);return s;}
std::string gen(mt19937_64 &r,int n){string w;while((int)w.size()<n){int a=r()%4;w+='0'+a;bool ok=true;for(int l=1;2*l<=(int)w.size();l++)if(w.compare(w.size()-2*l,l,w,w.size()-l,l)==0){ok=false;break;}if(!ok)w.pop_back();}return w;}
int main(){mt19937_64 r(471234);for(int j=0;j<1000;j++){int n=1+r()%130;auto w=gen(r,n);int l=1+r()%n;auto a=slow(w,l),b=fast(w,l);if(a!=b){cerr<<"FAIL "<<w<<" "<<l<<"\n";return 1;}}cout<<"1000 independently checked random cases passed\n";for(int n:{100,250,500,1000}){auto w=gen(r,n);auto t=chrono::steady_clock::now();int s=0;for(int j=0;j<10;j++)s+=score(slow(w,n));double old=chrono::duration<double>(chrono::steady_clock::now()-t).count()/10;t=chrono::steady_clock::now();int ss=0;for(int j=0;j<100;j++)ss+=score(fast(w,n));double now=chrono::duration<double>(chrono::steady_clock::now()-t).count()/100;cout<<n<<" score "<<ss/100<<" direct "<<old<<" fast "<<now<<" ratio "<<old/now<<endl;if(s*10!=ss)return 1;}}
