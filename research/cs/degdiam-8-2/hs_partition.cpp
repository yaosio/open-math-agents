#include<bits/stdc++.h>
using namespace std;using U=uint64_t;U all=(1ULL<<49)-1;
struct Cl{U S;int d;};vector<Cl>C,perfect;vector<int> by[49];vector<int>path;long long nodes=0,pairs=0;int best=24;auto st=chrono::steady_clock::now();
bool dfs(U R,int cost,int k){nodes++;if(!k)return R==0;if(cost+4*k>=best)return false;
 // Choose the most constrained uncovered vertex. Only compatible classes
 // are considered; a class with excess over remaining budget is skipped.
 vector<int>pick;int minc=INT_MAX;for(U q=R;q;q&=q-1){int u=__builtin_ctzll(q);vector<int>L;for(int i:by[u])if(C[i].d+cost+4*(k-1)<best&&!(C[i].S&~R))L.push_back(i);
  if(L.empty())return false;if((int)L.size()<minc){minc=L.size();pick=move(L);if(minc==1)break;}}
 for(int i:pick){path.push_back(i);if(dfs(R^C[i].S,cost+C[i].d,k-1))return true;path.pop_back();}return false;}
int main(){ifstream f("hs-classes-8.txt");U s;int d;while(f>>s>>d){if(!d){perfect.push_back({s,d});continue;}if(d>7)continue;int i=C.size();C.push_back({s,d});for(U q=s;q;q&=q-1)by[__builtin_ctzll(q)].push_back(i);}
 cout<<"perfect "<<perfect.size()<<" other "<<C.size()<<endl;for(int i=0;i<(int)perfect.size();i++)for(int j=0;j<i;j++)if(!(perfect[i].S&perfect[j].S)){
  pairs++;path.clear();U R=all^(perfect[i].S|perfect[j].S);if(dfs(R,0,5)){int d=0;for(int k:path)d+=C[k].d;cout<<"FOUND "<<d<<" pairs "<<pairs<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;ofstream o("hs-partition-improved.txt");o<<perfect[i].S<<"\n"<<perfect[j].S<<"\n";for(int k:path)o<<C[k].S<<"\n";return 0;}}
 cout<<"EXACT no cost <24; pairs "<<pairs<<" nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
