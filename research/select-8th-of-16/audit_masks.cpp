#define main fast_old_main
#include "fast_search.cpp"
#undef main
int main(){
 long long masks=0;for(int n=1;n<=16;n++)for(int k=0;k<=n;k++){
  unsigned full=(1u<<n)-1,L=(1u<<k)-1;
  for(unsigned a=0;a<=full;a++)if(popcount(a)==k){assert(a==L);L=nextSameCardinality(L,full);masks++;}
  assert(L>full);
 }
 load("oracle.bin");int checked=0;
 for(size_t i=0;i<oracle.size();i+=791){auto&r=oracle[i];P p;p.n=r.n;p.k=r.k;copy(r.a.begin(),r.a.end(),p.a.begin());p.transpose();
 H c1,p1,c2,p2,c3,p3;scanAllMasks=true;int a=staticlb(p,&c1,&p1);scanAllMasks=false;int b=staticlb(p,&c2,&p2);useIdealMasks=true;int d=staticlb(p,&c3,&p3);useIdealMasks=false;assert(a==b&&b==d&&c1==c2&&c2==c3&&p1==p2&&p2==p3);checked++;}
 cout<<"Exact combination iterator "<<masks<<" masks; identical static outputs on "<<checked<<" sampled posets."<<endl;
}
