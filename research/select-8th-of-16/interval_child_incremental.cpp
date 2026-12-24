#define INTERVAL_LIB
#include "interval_potential.cpp"
int main(){
 setup_interval();int sid,id,n,k,b,g,x;long long parents=0,groups=0,hit=0,hg=0,oldFull=0,oldFullG=0,queries=0,newQ=0,oldQ=0;auto start=chrono::steady_clock::now();
 while(cin>>sid>>id>>n>>k>>b>>g){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){cin>>x;p.a[i]=x;}p.transpose();parents++;groups+=g;
  long long q=0,h=0,o=0;array<int,16>rep{};array<U,16>seen{};
  for(int i=0;i<n;i++){rep[i]=i;for(int j=0;j<i;j++)if(p.a[i]==p.a[j]&&p.b[i]==p.b[j]){rep[i]=rep[j];break;}}
  for(int a=0;a<n;a++)for(int c=a+1;c<n;c++)if(!((p.a[a]|p.b[a])&bit(c))){
   int i=min(rep[a],rep[c]),j=max(rep[a],rep[c]);if(seen[i]&bit(j))continue;seen[i]|=bit(j);q++;
   auto A=p.child(a,c),B=p.child(c,a);uint64_t o1,o2;auto p1=interval(A,&o1),p2=interval(B,&o2);
   bool old=max(staticlb(A),staticlb(B))>b-1;bool now=old||max(p1,p2)>(1ull<<(b-1));
   h+=now;o+=old;
  }
  queries+=q;newQ+=h;oldQ+=o;if(h==q){hit++;hg+=g;}if(o==q){oldFull++;oldFullG+=g;}
  if(h)cout<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<" "<<q<<" "<<o<<" "<<h<<"\n";
 }
 cerr<<"parents "<<parents<<" groups "<<groups<<" full "<<hit<<" fullGroups "<<hg<<" oldFull "<<oldFull<<" oldFullGroups "<<oldFullG<<" queries "<<queries<<" old "<<oldQ<<" new "<<newQ<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
