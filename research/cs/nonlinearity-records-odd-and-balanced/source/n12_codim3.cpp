#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <chrono>
using namespace std; using U=uint64_t;
int q(int x){return __builtin_parity(((x&7)&(x>>3)));}
vector<int> z; U neg[36]; int perm[36];vector<int> p;long long nodes=0,sol=0;int first[36];
void dfs(int j,U avail,array<U,19> load,int centroid){
 ++nodes;
 if(j==(int)p.size()){if(centroid==0){++sol;if(sol<=10){printf(" witness weights");for(int i=0;i<j;i++)printf(" %d:%d",z[first[i]],p[i]);puts("");}}return;}
 int w=p[j];U banned=0;for(int i=19-w;i<19;i++)banned|=load[i];
 while(avail){int k=__builtin_ctzll(avail);avail&=avail-1;if(neg[k]&banned)continue;int c=centroid^((w&1)?z[k]:0);
  if(j==(int)p.size()-1 && c)continue;
  auto l=load;for(int i=18-w;i>=0;i--){U bit=l[i]&neg[k];l[i]^=bit;l[i+w]|=bit;}
  first[j]=k;U a=((j+1<(int)p.size() && p[j+1]==w)?avail:((1ULL<<z.size())-1));
  for(int i=0;i<=j;i++)a&=~(1ULL<<first[i]);
  dfs(j+1,a,l,c);
 }
}
void run(){int N=p.size();int E=0;for(int a:p)E+=a*a;if(E<144||p[0]+p[1]>11)return;for(int a:p)printf("%d,",a);printf(" E=%d",E);fflush(stdout);auto n0=nodes,s0=sol;array<U,19> l{};l[0]=~(neg[0]|neg[1]);l[p[0]]=neg[0]&~neg[1];l[p[1]]|=neg[1]&~neg[0];l[p[0]+p[1]]=neg[0]&neg[1];first[0]=0;first[1]=1;dfs(2,((1ULL<<z.size())-1)&~3ULL,l,(p[1]&1)?z[1]:0);printf(" nodes=%lld,solutions=%lld\n",nodes-n0,sol-s0);fflush(stdout);}
void parts(int rem,int m){if(!rem){run();return;}for(int i=min(rem,m);i;i--){if(p.size()==1 && p[0]+i>11)continue;p.push_back(i);parts(rem-i,i);p.pop_back();}}
int main(){for(int a=0;a<64;a++)if(!q(a))z.push_back(a);assert(z.size()==36&&z[0]==0&&z[1]==1);for(int k=0;k<36;k++)for(int a=0;a<64;a++){int w=q(a)^__builtin_parity(a&z[k]);if(w)neg[k]|=1ULL<<a;}for(int k=0;k<36;k++){assert(__builtin_popcountll(neg[k])==28);for(int j=0;j<k;j++)assert(__builtin_popcountll(neg[k]&neg[j])==12);}parts(32,7);printf("total nodes %lld sol %lld\n",nodes,sol);}
