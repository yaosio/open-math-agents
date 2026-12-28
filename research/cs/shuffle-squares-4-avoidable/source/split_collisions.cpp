#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
bool ssrec(uint32_t w,int n,int i,uint32_t q,int l){
 if(i==n)return l==0;
 if(l>n-i)return false;
 int a=(w>>(2*i))&3;
 return (l && (q&3)==a && ssrec(w,n,i+1,q>>2,l-1)) || ssrec(w,n,i+1,q|(a<<(2*l)),l+1);
}
bool bad(uint32_t w,int n){int parity=0;for(int i=n-1;i>=0;i--){parity^=1<<((w>>(2*i))&3); if(!parity && ssrec(w>>(2*i),n-i,0,0,0))return true;}return false;}
int main(int argc,char**argv){
 int N=argc>1?atoi(argv[1]):14;
 vector<pair<uint32_t,int>> F={{0,0}},G;
 for(int n=1;n<=N;n++){
  G.clear();for(auto [w,k]:F)for(int c=0;c<min(4,k+1);c++){uint32_t z=w|(c<<(2*(n-1)));if(!bad(z,n))G.emplace_back(z,max(k,c+1));}
  F.swap(G);cerr<<n<<" "<<F.size()<<endl;
 }
 int K=1<<N;uint64_t total=0,duplicates=0,ambiguous=0,words=0;
 vector<uint32_t> selected(K);vector<uint64_t> pairs(K);
 for(int i=0;i<K;i++)selected[i]=_pdep_u32(i,0x55555555)*3;
 const uint32_t full=(1u<<(2*N))-1;
 for(auto [w,k]:F){
  for(int i=0;i<K;i++){
   uint32_t m=selected[i],a=_pext_u32(w,m),b=_pext_u32(w,full^m);int s=__builtin_popcount((unsigned)i);
   uint64_t key=a|((uint64_t)b<<(2*s))|((uint64_t)s<<(2*N));
   pairs[i]=(key<<N)|i;
  }
  sort(pairs.begin(),pairs.end());
  int dup=0,amb=0;
  for(int i=0;i<K;){
   int j=i+1;uint64_t key=pairs[i]>>N;while(j<K&&(pairs[j]>>N)==key)++j;
   if(j-i>1){dup+=j-i-1;amb+=j-i;}
   i=j;
  }
  int weight=k==4||k==3?24:k==2?12:4;
  total+=(uint64_t)weight*K;duplicates+=(uint64_t)weight*dup;ambiguous+=(uint64_t)weight*amb;words+=(dup>0)*weight;
 }
 cout<<N<<" weighted split histories "<<total<<" duplicates "<<duplicates<<" ambiguous "<<ambiguous<<" ambiguous words "<<words<< " fraction "<< setprecision(10)<<double(duplicates)/total<<endl;
}
