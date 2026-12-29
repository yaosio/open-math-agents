// Exact bounded clique search in the 108-group quotient. Search 34 full
// groups, then 33 plus one fixed singleton in each of four cosets. A cap is UNKNOWN.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;W adj[108],all;int T;uint64_t nodes,cap;bool stopped;vector<int> path,answer;
int low(W q){U a=q;return a?__builtin_ctzll(a):64+__builtin_ctzll(U(q>>64));}int pc(W q){return __builtin_popcountll(U(q))+__builtin_popcountll(U(q>>64));}
bool dfs(W q){
 if(++nodes>cap){stopped=true;return false;}
 if((int)path.size()==T){answer=path;return true;}
 if(pc(q)+(int)path.size()<T)return false;
 int V[108],C[108],n=0,col=0;
 while(q){col++;W r=q;while(r){int i=low(r);W b=W(1)<<i;r&=~b;q&=~b;r&=~adj[i];V[n]=i;C[n++]=col;}}
 W p=0;for(int i=0;i<n;i++)p|=W(1)<<V[i];
 for(int j=n-1;j>=0;j--){if(C[j]+(int)path.size()<T)return false;int i=V[j];W b=W(1)<<i;path.push_back(i);if(dfs(p&adj[i]))return true;path.pop_back();if(stopped)return false;p&=~b;}
 return false;
}
int main(int argc,char**argv){cap=stoull(argv[2]);ifstream in(argv[1]);int id,n,m,total[3]={};auto start=chrono::steady_clock::now();
 while(in>>id>>n>>m){assert(n==108);all=(W(1)<<n)-1;for(int i=0;i<n;i++)adj[i]=all^(W(1)<<i);for(int z=0;z<m;z++){int a,b;in>>a>>b;adj[a]&=~(W(1)<<b);adj[b]&=~(W(1)<<a);}W p[5];p[0]=all;for(int g=1;g<=4;g++){p[g]=all;int k;in>>k;for(int j=0;j<k;j++){int a;in>>a;p[g]&=~(W(1)<<a);}}
  for(int g=0;g<5;g++){T=g?33:34;nodes=0;stopped=false;path.clear();bool ok=dfs(p[g]);int rc=ok?10:stopped?0:20;total[rc==10?0:rc==20?1:2]++;cout<<id<<" "<<g<<" "<<rc<<" "<<nodes;if(ok){for(int i:answer)cout<<" "<<i;cout<<endl;return 0;}cout<<endl;}
 }
 cerr<<"SAT "<<total[0]<<" UNSAT "<<total[1]<<" cap "<<total[2]<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
