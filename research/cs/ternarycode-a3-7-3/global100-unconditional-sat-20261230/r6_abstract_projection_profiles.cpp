// Abstract cost-weighted triple supports at total cost 6.
// All actual codes have >=6 covered coordinates (crossing). No word sets.
#include<bits/stdc++.h>
using namespace std;vector<int>T;int J[35][35];array<int,4>P{};vector<int>S;set<array<int,4>> out;uint64_t valid=0,total=0;
void dfs(int lo,int depth,int cov){
 if(depth==6){total++;if(__builtin_popcount((unsigned)cov)<6)return;valid++;assert(accumulate(P.begin(),P.end(),0)==36);out.insert(P);return;}
 for(int i=lo;i<35;i++){P[3]++;for(int j:S)P[J[i][j]]+=2;S.push_back(i);dfs(i,depth+1,cov|T[i]);S.pop_back();for(int j:S)P[J[i][j]]-=2;P[3]--;}
}
int main(){for(int i=0;i<128;i++)if(__builtin_popcount((unsigned)i)==3)T.push_back(i);assert(T.size()==35);for(int i=0;i<35;i++)for(int j=0;j<35;j++)J[i][j]=__builtin_popcount((unsigned)(T[i]&T[j]));dfs(0,0,0);cerr<<"total "<<total<<" valid supports "<<valid<<" profiles "<<out.size()<<"\n";for(auto p:out)cout<<p[0]<<" "<<p[1]<<" "<<p[2]<<" "<<p[3]<<"\n";}
