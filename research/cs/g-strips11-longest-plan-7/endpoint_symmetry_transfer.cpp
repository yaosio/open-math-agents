// Local guard OR semilattice generators: every nonempty mask that is
// not a union of strictly smaller available masks must be represented
// by at least one guard with equal local mask. This is necessary and
// sufficient for all masks to be reproducible. Search signed permutations
// and reversal images of already verified saturation templates.
#include<bits/stdc++.h>
using namespace std;using U=__uint128_t;using Row=array<unsigned,14>;
U T[14],OLD[14];int first(U x){return(uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
Row read(string f){Row a{};ifstream x(f);int p,e;while(x>>p>>e)a[e]|=1<<p;return a;}
Row rev(Row const&a){Row b{};for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(a[e]>>p&1)b[e^1]|=1<<(p/2==e/2?e:p);return b;}
Row trans(Row const&a,array<int,7>const&p,int b){int m[14];for(int i=0;i<7;i++)for(int s=0;s<2;s++)m[2*i+s]=2*p[i]+(s^(b>>i&1));Row z{};for(int e=0;e<14;e++){unsigned v=a[e];while(v){int q=__builtin_ctz(v);v&=v-1;z[m[e]]|=1<<m[q];}}return z;}
struct Region{U V;int pairs,orbits;array<vector<unsigned>,14>need;bool found=false;};
int main(int argc,char**argv){for(int p=0;p<14;p++)for(int u=0;u<128;u++)if((u>>(p/2)&1)==p%2)T[p]|=U(1)<<u;for(int e=0;e<14;e++)OLD[e]=T[e^1];
 Row B=read(argv[1]);ifstream f(argv[2]);int N;f>>N;vector<Region>R(N);for(auto&r:R){uint64_t lo,hi;f>>lo>>hi>>r.orbits>>r.pairs;r.V=U(lo)|(U(hi)<<64);
  for(int e=0;e<14;e++){U m=0,z=r.V&OLD[e];while(z){int u=first(z);z&=z-1;if(r.V>>(u^(1<<(e/2)))&1)m|=U(1)<<u;}map<U,unsigned>C;for(int p=0;p<14;p++)if(B[e]>>p&1){U a=T[p]&m;if(a)C[a]|=1<<p;}
   for(auto[a,g]:C){U u=0;for(auto[b,h]:C)if(b!=a&&!(b&~a))u|=b;if(u!=a)r.need[e].push_back(g);}
  }
 }
 int found=0,orbits=0,pairs=0;for(int k=3;k<argc;k++){Row A=read(argv[k]),Brev=rev(A);array<int,7>p;iota(p.begin(),p.end(),0);do{for(int b=0;b<128;b++)for(int v=0;v<2;v++){Row C=trans(v?Brev:A,p,b);
  for(int i=0;i<N;i++)if(!R[i].found){bool ok=true;for(int e=0;e<14&&ok;e++)for(unsigned g:R[i].need[e])if(!(g&C[e])){ok=false;break;}
   if(ok){R[i].found=true;found++;orbits+=R[i].orbits;pairs+=R[i].pairs;cout<<"COVER region "<<i<<" via "<<argv[k]<<" reverse "<<v<<" complement "<<b<<" perm ";for(int x:p)cout<<x;cout<<" orbits "<<R[i].orbits<<endl;}}
  if(found==N)break;
 }if(found==N)break;}while(next_permutation(p.begin(),p.end()));if(found==N)break;}
 cout<<"DONE regions "<<found<<" of "<<N<<" orbits "<<orbits<<" pairs "<<pairs<<endl;
}
