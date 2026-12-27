#include<bits/stdc++.h>
using namespace std;using Q=array<int,16>;using L3=array<int,8>;int F[1024],g[1024];vector<int>P;set<Q>live;set<L3>special;long long rank4=0,rank3=0;
void check(Q q){int s=0;for(int x:q)s+=abs(F[x]);if(s>=1024){sort(q.begin(),q.end());live.insert(q);}}
int main(){for(int i=0;i<1024;i++){cin>>F[i];if(abs(F[i])>26)P.push_back(i);}for(int i=0;i<1024;i++)cin>>g[i];
 // Independent generation from all 5-element high subsets.
 for(int i=0;i<(int)P.size();i++)for(int j=i+1;j<(int)P.size();j++)for(int k=j+1;k<(int)P.size();k++)for(int l=k+1;l<(int)P.size();l++)for(int m=l+1;m<(int)P.size();m++){
  int a=P[i],n=1;int span[16]={0};for(int x:{P[j],P[k],P[l],P[m]}){int b=x^a;bool in=false;for(int z=0;z<n;z++)if(span[z]==b)in=true;if(in)continue;for(int z=0;z<n;z++)span[n+z]=span[z]^b;n*=2;}
  if(n==16){Q q;for(int z=0;z<16;z++)q[z]=span[z]^a;check(q);rank4++;}
  else if(n==8){L3 l;int s=0;for(int z=0;z<8;z++)l[z]=span[z]^a,s+=abs(F[l[z]]);if(s>=1024-8*26){sort(l.begin(),l.end());special.insert(l);}}
 }
 for(auto L:special)for(int x=0;x<1024;x++){if(binary_search(L.begin(),L.end(),x))continue;Q q;for(int i=0;i<8;i++)q[i]=L[i],q[i+8]=L[i]^L[0]^x;check(q);rank3++;}
 cerr<<"5-subsets rank4 "<<rank4<<" special3 "<<special.size()<<" extensions "<<rank3<<" magnitude survivors "<<live.size()<<endl;
 int modes=0;for(auto Q:live){
  vector<int>K;for(int v=0;v<1024;v++){bool ok=true;for(int a:Q)if(__builtin_parity(v&(a^Q[0]))){ok=false;break;}if(ok)K.push_back(v);}
  assert(K.size()==64);bitset<1024>seen;for(int v:K)seen.set(v);
  for(int x=1;x<1024;x++)if(!seen[x]){
   bool ok=true;for(int v:K){seen.set(x^v);if(g[x^v] !=g[x]*(1-2*__builtin_parity(v&Q[0])))ok=false;}
   if(ok){int z=1024*g[x]*(1-2*__builtin_parity(x&Q[0]));cout<<"MODE "<<x<<" "<<z;for(int a:Q)cout<<" "<<a;cout<<endl;modes++;}
  }
 }
 cerr<<"modes "<<modes<<endl;
}
