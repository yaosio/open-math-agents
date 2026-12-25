#define main collect_main
#include "prefix_collect.cpp"
#undef main
int eccentricity(Mask const&m){U fr=1,seen=1;int t=0;while((fr=step(fr,m)&~seen)){seen|=fr;t++;}return t;}
int main(){mt19937 rng(9819);int D[128];long long tests=0;
 for(n=3;n<=7;n++){N=1<<n;full=N==128?~U(0):(bit(N)-1);fill(T,T+14,0);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
 for(int k=0;k<10000;k++){Node s;auto pct=5+rng()%70;for(int p=0;p<2*n;p++)for(int e=0;e<2*n;e++)if(p!=e&&rng()%100<pct)s.a[e]|=1u<<p;Mask g=masks(s);assert(eccentricity(g)==distances(g,0,D));tests++;}}
 cout<<tests<<" per-graph exact eccentricity comparisons passed\n";}
