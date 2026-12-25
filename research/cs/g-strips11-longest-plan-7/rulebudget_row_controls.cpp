#include "rulebudget_test_source.cpp"
int main(){mt19937 rng(571);int tests=0;
 for(n=2;n<=7;n++){
  N=1<<n;full=N==128?~U(0):bit(N)-1;fill(T,T+14,0);rowcache.clear();for(int u=0;u<N;u++)for(int p=0;p<2*n;p++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];
  for(int m=1;m<(1<<(2*n));m++){int p=__builtin_ctz((unsigned)m);UNI[m]=UNI[m&(m-1)]|T[p];}
  for(int k=0;k<1500;k++){
   S s;int e=rng()%(2*n);guardcap=1+rng()%min(3,2*n-1);s.a[e]=(rng()&((1<<(2*n))-1))&~(1u<<e);
   int nk=rng()%6;for(int i=0;i<nk;i++){uint16_t c=(rng()&s.a[e]);if(c)addcl(s,e,c);}
   RowInfo expected;expected.guaranteed=full;uint16_t A=s.a[e],q=A;
   while(true){if(__builtin_popcount((unsigned)q)<=guardcap){bool good=true;for(int j=0;j<s.k[e];j++)if(!(q&s.cl[e][j]))good=false;if(good){expected.feasible=true;expected.minimum=min(expected.minimum,__builtin_popcount((unsigned)q));expected.possible|=q;expected.guaranteed&=UNI[q];}}
    if(!q)break;q=(q-1)&A;
   }
   auto got=rowinfo(s,e);assert(got.feasible==expected.feasible);if(got.feasible){assert(got.possible==expected.possible&&got.guaranteed==expected.guaranteed&&got.minimum==expected.minimum);}tests++;
  }
 }
 cout<<"Bounded-guard row controls "<<tests<<" exact subset comparisons, all identical\n";
}
