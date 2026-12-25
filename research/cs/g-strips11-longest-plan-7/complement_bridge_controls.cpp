#define main collect_main
#include "prefix_collect.cpp"
#undef main
struct S{uint16_t a[14]{};};
#include "complement_bridge_bound.hpp"
int main(){n=7;N=128;full=~U(0);for(int p=0;p<14;p++)for(int u=0;u<128;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 mt19937 rng(992);long long paths=0,checks=0,all=0;int maxd=0;
 for(int it=0;it<3000;it++){
  // random connected tree or unicyclic incidence, occasionally two
  // cycles; possibly split bins, which only weakens real local rules.
  int bins=6+rng()%3,E[7][2],B[14];for(int i=0;i<bins-1;i++){E[i][0]=i+1;E[i][1]=rng()%(i+1);}for(int i=bins-1;i<7;i++){E[i][0]=rng()%bins;E[i][1]=rng()%bins;}
  for(int i=0;i<7;i++){if(rng()%2)swap(E[i][0],E[i][1]);B[2*i]=E[i][0];B[2*i+1]=E[i][1];}
  S s;Node a;
  for(int e=0;e<14;e++){if(rng()%5==0)s.a[e]=1<<(e^1);else for(int p=0;p<14;p++)if(p/2!=e/2&&B[p]==B[e]&&!(s.a[e]>>(p^1)&1)&&rng()%2)s.a[e]|=1<<p;a.a[e]=s.a[e];}
  auto g=masks(a);
  for(int start:rng()%2?vector<int>{0,17,54,127}:vector<int>{6,23,72,111}){int D[128];distances(g,start,D);
   // Exact maximum number of each variable's flips over all shortest
   // paths using DP in BFS order, compare for each designated bridge.
   int C[128][7]{};for(int d=1;d<128;d++)for(int u=0;u<128;u++)if(D[u]==d){for(int j=0;j<7;j++){int v=u^(1<<j),e=2*j+(u>>j&1);if(D[v]+1==d&&(g[e]&bit(v)))for(int k=0;k<7;k++)C[u][k]=max(C[u][k],C[v][k]+(k==j));}}
   for(int i=0;i<7;i++)if(E[i][0]!=E[i][1]){
    unsigned R=1u<<E[i][0],prev=0;while(R!=prev){prev=R;for(int j=0;j<7;j++)if(j!=i&&((R>>E[j][0]&1)||(R>>E[j][1]&1)))R|=(1u<<E[j][0])|(1u<<E[j][1]);}
    if(R>>E[i][1]&1)continue;
    for(int u=0;u<128;u++)if(D[u]!=255){assert(C[u][i]<=2-((start^u)>>i&1));checks++;}
   }
   S normalized;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(s.a[e]>>p&1)normalized.a[e^(start>>(e/2)&1)]|=1<<(p^(start>>(p/2)&1));
   for(int u=0;u<128;u++)if(D[u]!=255){paths++;assert(D[u]<=complement_bridge_upper(normalized,start^u,7));maxd=max(maxd,D[u]);}
  }
 }
 cout<<"Random forest/unicyclic/bicyclic graphs 3000, exact BFS endpoints "<<paths<<" bridge flip max checks "<<checks<<" observed max "<<maxd<<" PASS"<<endl;
}
