#define main old_main
#include "fast_search.cpp"
#undef main
extern "C" void init_known(){load("oracle.bin");loadSym();}
extern "C" int quick_known(const uint16_t *a,int n,int k){
 P p;p.n=n;p.k=k;for(int i=0;i<n;i++)p.a[i]=a[i];p.transpose();p=p.reduced();
 int v=knownFromReduced(p);if(v<0&&p.n>=8)v=symLower(p);return v;
}
extern "C" int quick_same(const uint16_t *a,int n,int k,const uint16_t *b,int m,int j){
 if(n!=m||k!=j)return 0;P p,q;p.n=q.n=n;p.k=q.k=k;
 for(int i=0;i<n;i++){p.a[i]=a[i];q.a[i]=b[i];}p.transpose();q.transpose();return equiv(p,q);
}
extern "C" int quick_normalize(const uint16_t *a,int n,int k,uint16_t *out,int *rank){
 P p;p.n=n;p.k=k;for(int i=0;i<n;i++)p.a[i]=a[i];p.transpose();p=p.reduced();*rank=p.k;
 for(int i=0;i<p.n;i++)out[i]=p.a[i];return p.n;
}
extern "C" void quick_child(const uint16_t *a,int n,int x,int y,uint16_t *out){
 P p;p.n=n;p.k=1;for(int i=0;i<n;i++)p.a[i]=a[i];p.transpose();p=p.child(x,y);
 for(int i=0;i<n;i++)out[i]=p.a[i];
}
