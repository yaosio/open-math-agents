#include <bits/stdc++.h>
using namespace std;using M=bitset<1024>;
vector<vector<int>> orbits;int idx[1024];M within[146],pairmask[146][146];
int m2(int n){return (n<<1)^((n&4)?11:0);}
int action(int n){int c=(n>>6)&7;return (n&512)|m2(n&7)|(m2((n>>3)&7)<<3)|((m2(c)^c)<<6);}
long long branches[8],full;
void dfs(vector<int>&sel,int next,const M&known){
 int k=sel.size();branches[k]++;
 if(k==7){full++;assert(known.count()!=1023);return;}
 int rem=7-k; // actual full-point coverage upper bound, not orbit masks
 if(known.count()+7*(rem*(4+7*k)+7*rem*(rem-1)/2)<1023)return;
 for(int j=next;j>=rem-1;--j){if(find(sel.begin(),sel.end(),j)!=sel.end())continue;M z=known|within[j];for(int i:sel)z|=pairmask[i][j];sel.push_back(j);dfs(sel,j-1,z);sel.pop_back();}
}
int main(){fill(idx,idx+1024,-1);for(int i=1023;i>0;i--)if(i!=512&&idx[i]==-1){vector<int>v;int j=i;do{idx[j]=orbits.size();v.push_back(j);j=action(j);}while(j!=i);assert(v.size()==7);orbits.push_back(v);}assert(orbits.size()==146);
 for(int i=0;i<146;i++){for(int x:orbits[i]){within[i].set(x);for(int y:orbits[i])if(x!=y)within[i].set(x^y);}for(int j=0;j<i;j++){for(int x:orbits[i])for(int y:orbits[j])pairmask[i][j].set(x^y);pairmask[j][i]=pairmask[i][j];}}
 for(int d:{1,65,64})for(int t:{512,0})for(int f:{64,0}){int w=(d==64?1:8)|t|f;vector<int>sel={idx[d],idx[d^512],idx[w]};M known;for(int i:sel){known|=within[i];for(int j:sel)if(i!=j)known|=pairmask[i][j];}dfs(sel,145,known);}
 cout<<"PASS full-point coverage reverse search";for(int i=3;i<=7;i++)cout<<" visits"<<i<<"="<<branches[i];cout<<" full="<<full<<" no 1023-point cover\n";
}
