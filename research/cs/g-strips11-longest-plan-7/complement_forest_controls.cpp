#define main collect_main
#include "prefix_collect.cpp"
#undef main
struct S{uint16_t a[14]{};};
#include "complement_forest_bound.hpp"
int main(){n=7;N=128;full=~U(0);for(int p=0;p<14;p++)for(int u=0;u<128;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<14;e++)OLD[e]=T[e^1];
 mt19937 rng(42);long long tested=0;int maximum=0;
 for(int it=0;it<3000;it++){int bin[14];for(int i=0;i<7;i++){int a=i+1,b=rng()%(i+1);if(rng()%2)swap(a,b);bin[2*i]=a;bin[2*i+1]=b;}
  S s;Node a;for(int e=0;e<14;e++){if(rng()%5==0)s.a[e]=1<<(e^1);else for(int p=0;p<14;p++)if(p!=e&&bin[p]==bin[e]&&rng()%2)s.a[e]|=1<<p;a.a[e]=s.a[e];}
  assert(complement_forest(s));auto g=masks(a);
  for(int z=0;z<128;z++){int D[128];int d=distances(g,z,D);assert(d<=49);maximum=max(maximum,d);tested++;}
 }
 cout<<"3000 random complement forests, "<<tested<<" independent all-start BFS, max "<<maximum<<" theorem PASS\n";
}
