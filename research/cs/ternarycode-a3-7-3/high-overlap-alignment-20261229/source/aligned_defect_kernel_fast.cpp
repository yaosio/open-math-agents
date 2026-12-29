// Exact same minimal-partner kernel as defect_budget_repair.py, using
// 128-bit blocker masks and packed bitsets. One initial defect pair.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using L=uint64_t;const int N=2187;
unsigned P[N];int W[100];U endpoint;
int pop(U u){return __builtin_popcountll(L(u))+__builtin_popcountll(L(u>>64));}
int low(U u){return L(u)?__builtin_ctzll(L(u)):64+__builtin_ctzll(L(u>>64));}
int hd(int a,int b){unsigned z=P[a]^P[b];return __builtin_popcount((z|(z>>1))&0x5555);}
int need(U u){return pop(u)+!(u&endpoint);}
int main(int ac,char**av){int r=atoi(av[1]);for(int i=0;i<N;i++){int q=i;for(int j=0;j<7;j++)P[i]|=(q%3)<<(2*j),q/=3;}
 bool in[N]={};for(int&i:W){cin>>i;assert(i>=0&&i<N&&!in[i]);in[i]=true;}int bad=0;for(int i=0;i<100;i++)for(int j=0;j<i;j++)if(hd(W[i],W[j])<3)bad++,endpoint|=U(1)<<i|U(1)<<j;assert(bad==1);
 vector<int>V;vector<U>M;int orig=0;for(int i=0;i<N;i++)if(!in[i]){U m=0;for(int j=0;j<100;j++)if(hd(i,W[j])<3)m|=U(1)<<j;if(pop(m)>0&&pop(m)<=r){orig++;if(need(m)<=r)V.push_back(i),M.push_back(m);}}
 int n=V.size(),sz=(n+63)/64;vector<vector<L>>adj(n,vector<L>(sz)),groups(100,vector<L>(sz));
 for(int i=0;i<n;i++){for(U q=M[i]&~endpoint;q;q&=q-1)groups[low(q)][i/64]|=L(1)<<(i%64);for(int j=i+1;j<n;j++)if(hd(V[i],V[j])>=3&&need(M[i]|M[j])<=r){adj[i][j/64]|=L(1)<<(j%64);adj[j][i/64]|=L(1)<<(i%64);}}
 vector<L>live(sz,~L(0));if(n%64)live.back()=(L(1)<<(n%64))-1;int rounds=0;
 while(true){vector<int>dead;for(int i=0;i<n;i++)if(live[i/64]>>(i%64)&1){for(U q=M[i]&~endpoint;q;q&=q-1){int d=low(q);bool ok=false;for(int k=0;k<sz;k++)if(adj[i][k]&groups[d][k]&live[k]){ok=true;break;}if(!ok){dead.push_back(i);break;}}}if(dead.empty())break;rounds++;for(int i:dead)live[i/64]&=~(L(1)<<(i%64));}
 vector<int>A;for(int i=0;i<n;i++)if(live[i/64]>>(i%64)&1)A.push_back(i);
 cout<<orig<<" "<<A.size()<<" "<<rounds<<"\n";for(int i:A)cout<<V[i]<<" "<<L(M[i])<<" "<<L(M[i]>>64)<<"\n";
 for(int i=0;i<(int)A.size();i++)for(int j=i+1;j<(int)A.size();j++)if(!(adj[A[i]][A[j]/64]>>(A[j]%64)&1))cout<<i<<" "<<j<<"\n";
}
