#include<bits/stdc++.h>
using namespace std;
struct Bits{array<uint64_t,32>a{};};
int N,n,d,target,words,best=0;long long nodes=0;vector<string>C;vector<array<Bits,5>>mask;vector<int>chosen(16,-1),winner;
int cnt(Bits const&a){int n=0;for(int i=0;i<words;i++)n+=__builtin_popcountll(a.a[i]);return n;}
Bits drop(Bits a,Bits const&b){for(int i=0;i<words;i++)a.a[i]&=~b.a[i];return a;}
void rec(Bits U,int rem){nodes++;int v=cnt(U);if(v<=best)return;if(!rem){best=v;winner=chosen;return;}
 int col=-1,bound=N+1;array<pair<int,Bits>,5>P;
 for(int i=0;i<n;i++)if(rem>>i&1){array<pair<int,Bits>,5>Q;int hi=0;for(int a=0;a<5;a++){Q[a].second=drop(U,mask[i][a]);Q[a].first=cnt(Q[a].second);hi=max(hi,Q[a].first);}if(hi<=best)return;if(hi<bound){bound=hi;col=i;P=Q;}}
 vector<int>order={0,1,2,3,4};sort(order.begin(),order.end(),[&](int a,int b){return P[a].first>P[b].first;});
 for(int a:order){if(P[a].first<=best)break;chosen[col]=a;rec(P[a].second,rem^(1<<col));chosen[col]=-1;}
}
int main(int ac,char**av){ifstream f(av[1]);string s;while(f>>s)C.push_back(s);N=C.size();n=C[0].size();d=atoi(av[2]);target=atoi(av[3]);words=(N+63)/64;assert(words<=32);mask.resize(n);Bits U;
 for(int i=0;i<N;i++){U.a[i/64]|=1ULL<<(i%64);for(int j=0;j<n;j++)mask[j][C[i][j]-'0'].a[i/64]|=1ULL<<(i%64);}
 auto t=chrono::steady_clock::now();rec(U,(1<<n)-1);cout<<"EXACT alphabet restriction max "<<best<<" target "<<target<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 vector<string>A;for(auto&w:C){bool ok=true;for(int i=0;i<n;i++)if(w[i]-'0'==winner[i])ok=false;if(ok){string z=w;for(int i=0;i<n;i++)if(z[i]-'0'>winner[i])z[i]--;A.push_back(z);}}assert((int)A.size()==best);if(best>=target){for(int i=0;i<best;i++)for(int j=0;j<i;j++){int h=0;for(int k=0;k<n;k++)h+=A[i][k]!=A[j][k];assert(h>=d);}ofstream o("answer-"+to_string(n)+"-"+to_string(d)+"-alphabet-restriction.txt");for(auto&w:A)o<<w<<"\n";}
}
