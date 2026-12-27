#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using B=bitset<1024>;int R[1024],g[1024];struct P{vector<int>b,chars;int j,tar;B cent;};vector<P>cs;
int main(int argc,char**argv){ifstream pp(argv[1]),cand(argv[2]);for(int &x:R)cin>>x;for(int &x:g)cin>>x;int d,j,margin;while(pp>>d>>j>>margin){P p;p.b.resize(d);for(int &x:p.b)pp>>x;p.chars={0};for(int x:p.b){int n=p.chars.size();for(int k=0;k<n;k++)p.chars.push_back(p.chars[k]^x);}p.chars.erase(p.chars.begin());p.j=j;p.tar=208/(1<<d)-(j==0?6:0);for(int x=0;x<1024;x++){bool ok=true;for(int u:p.b)if(__builtin_parity(u&x)){ok=false;break;}if(ok)p.cent.set(x);}cs.push_back(p);}
 // Alternative order: smaller subspaces first, no margin sorting.
 vector<B>orth(1024);for(int a=0;a<1024;a++)for(int c=0;c<1024;c++)if(!__builtin_parity(a&c))orth[a].set(c);
 int id,n,M,cv,ci;U sub;bool more=bool(cand>>ci>>sub);long long cnt=0,ill=0,pre=0,newc=0;
 while(cin>>id>>n>>M>>cv){int K[8];for(int &x:K)cin>>x;vector<int>xs(n);for(int &x:xs)cin>>x;if(n>40)continue;if(!more||ci!=id)continue;
 vector<int>Q;for(int x=0;x<1024;x++){bool ok=true;for(int k:K)if(__builtin_parity(x&(k&1023))!=(k>>10)){ok=false;break;}if(ok)Q.push_back(x);}assert(Q.size()==128);
 while(more&&ci==id){cnt++;array<int,1024>r;copy(R,R+1024,r.begin());int total=0;for(int x:Q){int v=R[x];for(int i=0;i<n;i++)if(sub>>i&1)v+=g[xs[i]]*(1-2*__builtin_parity(xs[i]&x));r[x]=(v%3+3)%3;total+=r[x];}assert(total<=M);more=bool(cand>>ci>>sub);if(r[0]){ill++;continue;}
 vector<int>nonzero;for(int x=0;x<1024;x++)if(r[x])nonzero.push_back(x);
 auto W=r;for(int k=1;k<1024;k*=2)for(int i=0;i<1024;i+=2*k)for(int j=i;j<i+k;j++){int x=W[j],y=W[j+k];W[j]=x+y;W[j+k]=x-y;}assert(W[0]<=202&&W[0]%3==1);for(int u=1;u<1024;u++)assert((W[u]%3+3)%3!=1);
 B covered;for(auto&p:cs){if((p.cent&~covered).none())continue;bool ok=true;for(int u:p.chars)if(W[u]%3){ok=false;break;}if(!ok)continue;
 int mass=0;for(int x:nonzero){int h=0;for(int k=0;k<(int)p.b.size();k++)h|=__builtin_parity(x&p.b[k])<<k;if(h==p.j)mass+=r[x];}if(mass>p.tar||(p.tar-mass)%3){covered|=p.cent;if(covered.all())break;}}
 if(covered.all()){pre++;continue;}
 vector<int>F;for(int u=1;u<1024;u++)if(W[u]%3==0)F.push_back(u);
 for(int a:F){for(int b:F){if(a>=b||b>(a^b)||W[a^b]%3)continue;B c=orth[a]&orth[b];if((c&~covered).none())continue;int m[4]={};for(int x:nonzero)m[__builtin_parity(x&a)+2*__builtin_parity(x&b)]+=r[x];bool bad=false;for(int j=0;j<4;j++){int tar=j?52:46;if(m[j]>tar||(tar-m[j])%3)bad=true;}if(bad)covered|=c;if(covered.all())break;}if(covered.all())break;}
 assert(covered.all());newc++;
 }
 }
 assert(!more);cout<<"PASS actual residue candidates "<<cnt<<" illegal "<<ill<<" direct seed cell cert "<<pre<<" direct new2 cell cert "<<newc<<endl;
}
