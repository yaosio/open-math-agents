#include <algorithm>
#include <cstdio>
#include <iostream>
#include <vector>
#include <chrono>
using namespace std;using U=__uint128_t;using L=unsigned long long;
int n,k;L nodes=0,limit;vector<U>C;
int pop(U a){return __builtin_popcountll((L)a)+__builtin_popcountll((L)(a>>64));}
L choose(int n,int k){if(k<0||k>n)return 0;L x=1;for(int i=1;i<=k;i++)x=x*(n-i+1)/i;return x;}
L rec(U D,U A,int r){
 if(++nodes>limit)throw 1;
 if(r<0||pop(A)<r)return 0;
 U best=0;int m=n+1;vector<U> R;
 for(U s:C)if(!(s&D)){U u=s&A;if(!u)return 0;int p=pop(u);if(p<m)m=p,best=u;R.push_back(u);}
 if(!best)return choose(pop(A),r);
 if(!r)return 0;
 // Greedy disjoint residual constraints lower bound.
 sort(R.begin(),R.end(),[](U a,U b){return pop(a)<pop(b);});
 U seen=0;int lb=0;for(U u:R)if(!(seen&u)){seen|=u;if(++lb>r)return 0;}
 L z=0;while(best){U b=best&(-best);best^=b;A^=b;z+=rec(D|b,A,r-1);}
 return z;
}
int main(){
 int m;cin>>n>>k>>m>>limit;for(int i=0;i<m;i++){int a;cin>>a;U z=0;while(a--){int j;cin>>j;z|=(U)1<<j;}C.push_back(z);}
 auto t=chrono::steady_clock::now();try{L v=rec(0,((U)1<<n)-1,k);cout<<v;}catch(int){cout<<"UNKNOWN";}
 cout<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<"\n";
}
