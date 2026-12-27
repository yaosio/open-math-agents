#include<bits/stdc++.h>
using namespace std;using V=array<int,8>;using T=array<int,16>;int R[1024],W[1024];vector<int> F,RP;bool good[1024];set<V> P3;set<T>P4;
template<size_t N>void output(const array<int,N>&K,int dim){int m[N]={};for(int x:RP){int cell=0; // basis reconstructed from sorted K; actual K array order is not basis indexing
 // use independently chosen greedy basis
 }
}
template<size_t N>void check(const array<int,N>&K,int d){vector<int>B,S={0};for(int x:K)if(find(S.begin(),S.end(),x)==S.end()){int n=S.size();for(int i=0;i<n;i++)S.push_back(S[i]^x);B.push_back(x);}assert((int)B.size()==d);int mass[N]={};for(int x:RP){int j=0;for(int i=0;i<d;i++)j|=__builtin_parity(x&B[i])<<i;mass[j]+=R[x];}
 int bound=208/N;for(int j=0;j<N;j++){int tar=bound-(j==0?6:0);if(mass[j]>tar){cout<<d<<" "<<j<<" "<<mass[j]-tar;for(int x:B)cout<<" "<<x;cout<<"\n";}}}
int main(){for(int i=0;i<1024;i++){cin>>R[i];if(R[i])RP.push_back(i);}for(int u=1;u<1024;u++){for(int x:RP)W[u]+=R[x]*(1-2*__builtin_parity(x&u));if(W[u]%3==0)F.push_back(u),good[u]=1;}good[0]=1;
 // All canonical two-dimensional bases a<b<a^b; extend by c larger than all plane elements.
 for(int a:F)for(int b:F)if(a<b&&b<(a^b)&&good[a^b])for(int c:F)if(c>(a^b)&&good[a^c]&&good[b^c]&&good[a^b^c]){V K={0,a,b,a^b,c,a^c,b^c,a^b^c};sort(K.begin(),K.end());P3.insert(K);}
 cerr<<"3spaces "<<P3.size()<<endl;for(auto K:P3){check(K,3);for(int c:F)if(c>K.back()){bool ok=true;for(int x:K)if(!good[x^c]){ok=false;break;}if(ok){T Q;for(int i=0;i<8;i++)Q[i]=K[i],Q[i+8]=K[i]^c;sort(Q.begin(),Q.end());P4.insert(Q);}}}
 cerr<<"4spaces "<<P4.size()<<endl;set<array<int,32>>P5;for(auto K:P4){check(K,4);for(int c:F)if(c>K.back()){bool ok=true;for(int x:K)if(!good[x^c]){ok=false;break;}if(ok){array<int,32>Q;for(int i=0;i<16;i++)Q[i]=K[i],Q[i+16]=K[i]^c;sort(Q.begin(),Q.end());P5.insert(Q);}}}
 cerr<<"5spaces "<<P5.size()<<endl;for(auto Q:P5){vector<int>B,S={0};for(int x:Q)if(find(S.begin(),S.end(),x)==S.end()){int n=S.size();for(int i=0;i<n;i++)S.push_back(S[i]^x);B.push_back(x);}assert(B.size()==5);cout<<"5 0 0";for(int x:B)cout<<" "<<x;cout<<"\n";}
}
