#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using B=bitset<128>;int n[128],orig[128],v[128],u[128],W[128];B possign[128];int maxd;long long nodes[5],leaves,good;set<string>out;int best=9999;
void mod(int a,int delta){int old=n[a],now=old+delta;assert(0<=now&&now<=2);
 for(int b=1;b<128;b++)if(b!=a&&n[b]){int q=a^b;
 if(old){if(old==1&&n[b]==1)v[q]--;else u[q]--;}
 if(now){if(now==1&&n[b]==1)v[q]++;else u[q]++;}}
 n[a]=now;for(int q=1;q<128;q++)W[q]+=delta*(1-2*__builtin_parity(q&a));
}
int deficit(){int b=0;for(int q=1;q<128;q++)if(n[q]==1)b+=max(0,4-u[q]-v[q]);else if(n[q]==0)b+=max(0,8-2*u[q]-v[q]);return b;}
void result(){leaves++;int d=deficit();if(d<best){best=d;cerr<<"new best cap deficit "<<best<<" leaves "<<leaves<<endl;}if(d)return;string s;for(int x:n)s+=char(x);if(!out.insert(s).second)return;good++;int t=count(n+1,n+128,2);cout<<t;for(int i=1;i<128;i++)if(n[i]==2)cout<<" "<<i;for(int i=1;i<128;i++)if(n[i]==1)cout<<" "<<i;cout<<'\n';}
bool dfs(int left,int depth){nodes[depth]++;bool pass=true;int first=-1;
 B mustplus,mustminus; // constraint on source sign for maximal violations
 for(int q=1;q<128;q++){
  int w=W[q];if(abs(w)>16)pass=false,first=q;
  if(abs(w)>16+2*left)return false;
 }
 if(pass)result();
 if(!left)return false;
 B dest,src;for(int i=1;i<128;i++){if(n[i]<2&&n[i]>=orig[i])dest.set(i);if(n[i]>0&&n[i]<=orig[i])src.set(i);}
 // All extremal violations must improve. Otherwise pick one violated character,
 // since at least one remaining direct transfer improves it and can be first.
 // A removal cannot improve any violated quotient condition. A final addition
 // into b can improve q only if b=q or b^q is currently occupied.
 // If deficit exceeds the maximum ordinary per-addition gain, q itself must receive a point.
 int severe=0;B O;for(int q=1;q<128;q++)if(n[q])O.set(q);
 for(int q=1;q<128;q++)if(n[q]<2){
  int d=n[q]?4-u[q]-v[q]:8-2*u[q]-v[q];if(d<=0)continue;
  if(d>(n[q]?left:2*left)){if(!dest[q]||++severe>left)return false;if(left==1){dest.reset();dest.set(q);}}
  if(left==1){B D;D.set(q);for(int b=1;b<128;b++)if((b^q)!=0&&n[b^q])D.set(b);dest&=D;if(dest.none())return false;}
 }
 if(first>=0){for(int q=1;q<128;q++)if(abs(W[q])==16+2*left){if(W[q]>0){src&=possign[q];dest&=~possign[q];}else{src&=~possign[q];dest&=possign[q];}}if(W[first]>0){src&=possign[first];dest&=~possign[first];}else{src&=~possign[first];dest&=possign[first];}}
 for(int a=1;a<128;a++)if(src[a]){
  B cand=dest;cand.reset(a);
  if(left==1){for(int q=1;q<128;q++){int w=W[q],sg=possign[q][a]?1:-1;if(w==16&&sg==-1)cand&=~possign[q];if(w==-16&&sg==1)cand&=possign[q];}}
  if(cand.none())continue;mod(a,-1);
  for(int b=1;b<128;b++)if(cand[b]){
   mod(b,1);dfs(left-1,depth+1);mod(b,-1);
  }mod(a,1);
 }
 return false;
}
int main(int argc,char**argv){maxd=atoi(argv[1]);int t;cin>>t;n[0]=4;for(int i=0;i<t;i++){int x;cin>>x;n[x]=2;}for(int i=0;i<46-2*t;i++){int x;cin>>x;n[x]=1;}copy(n,n+128,orig);for(int i=1;i<128;i++)if(n[i])for(int j=1;j<i;j++)if(n[j]){if(n[i]==1&&n[j]==1)v[i^j]++;else u[i^j]++;}
 for(int w=1;w<128;w++)for(int i=0;i<128;i++){int s=1-2*__builtin_parity(w&i);if(s==1)possign[w].set(i);W[w]+=s*n[i];}dfs(maxd,0);cerr<<"depth "<<maxd<<" nodes";for(int i=0;i<=maxd;i++)cerr<<" "<<nodes[i];cerr<<" leaves "<<leaves<<" good "<<good<<" best "<<best<<endl;}
