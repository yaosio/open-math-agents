#include<bits/stdc++.h>
using namespace std;void wht(int*a){for(int s=1;s<64;s*=2)for(int i=0;i<64;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
int main(){ifstream f("a50-rank9-relcodes-16.bin",ios::binary);string w(64,0);int id=-1;while(f.read(w.data(),64)){id++;int n[64];for(int i=0;i<64;i++)n[i]=16-2*(unsigned char)w[i];wht(n);for(int&i:n)i/=64;if(n[0]>=2)continue;int a=max_element(n+1,n+64)-n,q=n[a],k=q-1;if(q!=3)continue;
 vector<int>C;for(int j=0;j<64;j++)if(j!=a)for(int i=0;i<n[j];i++)C.push_back(j);int m=C.size();for(int i=0;i<q;i++)C.push_back(a);
 int rr[6]={};for(int i=0;i<6;i++)for(int j=0;j<16;j++)if(C[j]>>i&1)rr[i]|=1<<j;
 // choose basis of Rperp with all-one and block-pair evaluation rows first.
 vector<int>B{65535};bitset<65536>span;span[0]=span[65535]=1;vector<int>S{0,65535};
 auto add=[&](int x){int n=S.size();for(int i=0;i<n;i++){int y=S[i]^x;span[y]=1;S.push_back(y);}B.push_back(x);};
 for(int i=0;i<k;i++)add((1<<(m+i))|(1<<15));
 for(int x=1;x<65536&&B.size()<10;x++)if(!span[x]){bool ok=true;for(int r:rr)if(__builtin_parity(x&r)){ok=false;break;}if(ok)add(x);}
 assert(B.size()==10);vector<int>T(16);
 for(int j=0;j<16;j++)for(int i=k+1;i<10;i++)if(B[i]>>j&1)T[j]|=1<<(i-k-1);
 int origin=T[0];for(int&x:T)x^=origin;int offset=T[15];for(int i=0;i<k;i++)offset^=T[m+i];
 vector<int>T0(T.begin(),T.begin()+m);sort(T0.begin(),T0.end());assert(unique(T0.begin(),T0.end())==T0.end());
 cout<<id<<" "<<q<<" "<<offset;for(int x:T0)cout<<" "<<x;cout<<endl;
 }}
