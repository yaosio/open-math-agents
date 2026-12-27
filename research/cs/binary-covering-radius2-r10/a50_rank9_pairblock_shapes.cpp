#include<bits/stdc++.h>
using namespace std;void wht(int*a){for(int s=1;s<64;s*=2)for(int i=0;i<64;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
int main(){unordered_set<int>exclude;ifstream l("a50-rank9-general-q4-pack.log");string line;while(getline(l,line)){istringstream is(line);int id;if(is>>id)exclude.insert(id);}ifstream f("a50-rank9-relcodes-16.bin",ios::binary);string w(64,0);int id=-1;while(f.read(w.data(),64)){id++;if(exclude.count(id))continue;int n[64];for(int i=0;i<64;i++)n[i]=16-2*(unsigned char)w[i];wht(n);for(int&i:n)i/=64;if(n[0]>=2||*max_element(n+1,n+64)>=3)continue;
 vector<int>R;for(int a=1;a<64;a++)if(n[a]==2)R.push_back(a);if(n[0]+R.size()<2)continue;
 int a=n[0]?0:R[0],b=n[0]?R[0]:R[1];int n1=a==0?1:2,n2=2;
 vector<int>C;for(int j=0;j<64;j++)if(j!=a&&j!=b)for(int i=0;i<n[j];i++)C.push_back(j);int m=C.size();for(int i=0;i<n1;i++)C.push_back(a);for(int i=0;i<n2;i++)C.push_back(b);
 int rr[6]={};for(int i=0;i<6;i++)for(int j=0;j<16;j++)if(C[j]>>i&1)rr[i]|=1<<j;
 vector<int>B{65535};bitset<65536>span;span[0]=span[65535]=1;vector<int>S{0,65535};auto add=[&](int x){int n=S.size();for(int i=0;i<n;i++){int y=S[i]^x;span[y]=1;S.push_back(y);}B.push_back(x);};
 add(((1<<n1)-1)<<m);add(3<<(m+n1));for(int x=1;x<65536&&B.size()<10;x++)if(!span[x]){bool ok=true;for(int r:rr)if(__builtin_parity(x&r)){ok=false;break;}if(ok)add(x);}
 assert(B.size()==10);vector<int>T(16);for(int j=0;j<16;j++)for(int i=3;i<10;i++)if(B[i]>>j&1)T[j]|=1<<(i-3);
 int origin=T[0];for(int&x:T)x^=origin;int d1=n1==2?(T[m]^T[m+1]):0,d2=T[m+n1]^T[m+n1+1];vector<int>T0(T.begin(),T.begin()+m);sort(T0.begin(),T0.end());assert(unique(T0.begin(),T0.end())==T0.end());
 cout<<id<<" "<<n1<<" "<<d1<<" "<<d2;for(int x:T0)cout<<" "<<x;cout<<endl;
 }}
