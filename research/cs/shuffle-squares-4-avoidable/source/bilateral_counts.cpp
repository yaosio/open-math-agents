#include <bits/stdc++.h>
using namespace std;
bool ssrec(uint64_t w,int n,int i,uint64_t q,int l){
 if(i==n)return l==0;
 if(l>n-i)return false;
 unsigned a=(w>>(2*i))&3;
 return (l && (q&3)==a && ssrec(w,n,i+1,q>>2,l-1)) || ssrec(w,n,i+1,q|(uint64_t(a)<<(2*l)),l+1);
}
bool bad(uint64_t w,int n){int parity=0;for(int i=n-1;i>=0;i--){parity^=1<<((w>>(2*i))&3); if(!parity && ssrec(w>>(2*i),n-i,0,0,0))return true;}return false;}
uint64_t rev(uint64_t w,int n){uint64_t z=0;for(int i=0;i<n;i++)z=(z<<2)|((w>>(2*i))&3);return z;}
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):14;
 vector<pair<uint64_t,int>> F={{0,0}},G;
 for(int n=1;n<=N;n++){
  G.clear();for(auto [w,k]:F)for(int c=0;c<min(4,k+1);c++){uint64_t z=w|(uint64_t(c)<<(2*(n-1)));if(!bad(z,n))G.emplace_back(z,max(k,c+1));}
  F.swap(G);
  if(n%2)continue;
  uint64_t counts[5][5][5]={};uint64_t pc[5][5]={};int maxm=-1;
  for(auto [w,k]:F){
   int lmask=0,rmask=0,parity=0;
   for(int i=0;i<n;i++)parity^=1<<((w>>(2*i))&3);
   auto W=rev(w,n);
   for(int a=0;a<4;a++){
    if(!bad(w|(uint64_t(a)<<(2*n)),n+1))rmask|=1<<a;
    if(!bad(W|(uint64_t(a)<<(2*n)),n+1))lmask|=1<<a;
   }
   int missing=0;
   for(int a=0;a<4;a++)if(lmask>>a&1)for(int b=0;b<4;b++)if((rmask>>b&1)&&((1<<a)^(1<<b))==parity)
    if(ssrec((w<<2)|a|(uint64_t(b)<<(2*(n+1))),n+2,0,0,0))missing++;
   int l=__builtin_popcount(lmask),r=__builtin_popcount(rmask);
   pc[__builtin_popcount(parity)][missing]++;counts[l][r][missing]++;
   if(missing>maxm){maxm=missing;if(missing>=2){cout<<"witness "<<n<<" p"<<__builtin_popcount(parity)<<" missing"<<missing<<" L"<<l<<" R"<<r<<" ";for(int j=0;j<n;j++)cout<<((w>>(2*j))&3);cout<<endl;}}
  }
  cout<<n<<" M "<<maxm<<" parity counts ";for(int p=0;p<=4;p+=2){cout<<"p"<<p<<":";for(int m=0;m<5;m++)cout<<pc[p][m]<<",";}
  cout<<" vulnerable:";for(int l=0;l<4;l++)for(int r=0;r<4;r++)if(counts[l][r][min(l,r)])cout<<"("<<l<<","<<r<<","<<counts[l][r][min(l,r)]<<")";cout<<endl;
 }
}
