// Astra's antichain-interval potential, independently implemented.
// Every integer count is exact; this screen is not yet a Lean theorem.
#define main fast_search_main
#include "fast_search.cpp"
#undef main
uint64_t choose_[17][17],weights[17][17][17];
void setup_interval(){
 for(int n=0;n<=16;n++){choose_[n][0]=choose_[n][n]=1;for(int j=1;j<n;j++)choose_[n][j]=choose_[n-1][j-1]+choose_[n-1][j];}
 // weights[k][i][d] depends additionally on n for max j, but
 // a binomial is zero when middle exceeds remaining minima.
 for(int k=1;k<=16;k++)for(int i=0;2*i<=k-1;i++)for(int d=1;d<=16;d++)
  for(int j=0;2*i+2*j+1<=d;j++)
   weights[k][i][d]+=choose_[i+j][i]*choose_[d][2*i+2*j+1];
}
uint64_t interval(const P&p, uint64_t*axis=nullptr){
 uint64_t total=0,old=0;
 for(int i=0;2*i<=p.k-1;i++){
  auto process=[&](U L,bool valid){
   U remain=p.full()^L;int d=0;for(U z=remain;z;z&=z-1)if(!(p.b[low(z)]&remain))d++;
   // |U| nonnegative automatically when M is chosen from available minima.
   total+=weights[p.k][i][d];
   if(i==0)old+=(1ull<<(d-1));
   else old+=choose_[d][2*i+1];
  };
  visitIdealMasks(p,p.k-1-2*i,0,0,process);
 }
 if(axis)*axis=old;return total;
}
#ifndef INTERVAL_LIB
int main(int argc,char**argv){
 setup_interval();
 if(argc>1&&string(argv[1])=="audit"){
  for(int n:{7,9,13,15,16}){P p;p.n=n;p.k=(n+1)/2;uint64_t old;auto v=interval(p,&old);cout<<"empty "<<n<<" k "<<p.k<<" axis "<<old<<" phi "<<v<<" bound "<<bit_width(v-1)<<"\n";}
  P p;p.n=16;p.k=8;for(int g=0;g<4;g++){p=p.child(4*g,4*g+1);p=p.child(4*g,4*g+2);p=p.child(4*g+2,4*g+3);}p=p.child(2,6);p=p.child(10,14);p=p.child(2,10);uint64_t old;cout<<"opening "<<interval(p,&old)<<" axis "<<old<<"\n";
  p=p.child(4,14);p=p.child(5,1);p=p.child(8,2);auto v=interval(p,&old);cout<<"separating "<<v<<" axis "<<old<<" bound "<<bit_width(v-1)<<"\n";
  return 0;
 }
 istream&in=cin;int sid,id,n,k,b,g,x;long long parents=0,groups=0,hit=0,hg=0,oldHit=0,oldG=0;map<pair<int,int>,array<long long,4>>strata;auto start=chrono::steady_clock::now();
 while(in>>sid>>id>>n>>k>>b>>g){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){in>>x;p.a[i]=x;}p.transpose();parents++;groups+=g;
  uint64_t old;auto v=interval(p,&old);bool win=v>(1ull<<b),previous=old>(1ull<<b);
  if(previous){oldHit++;oldG+=g;}if(win){hit++;hg+=g;cout<<"hit "<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<" "<<old<<" "<<v<<"\n";}
  auto &z=strata[{n,b}];z[0]++;z[1]+=g;z[2]+=win;z[3]+=win*g;
 }
 cerr<<"parents "<<parents<<" groups "<<groups<<" hit "<<hit<<" groupSaved "<<hg<<" oldHit "<<oldHit<<" oldG "<<oldG<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
 for(auto [p,z]:strata)if(z[2])cerr<<"stratum "<<p.first<<" "<<p.second<<" parents "<<z[0]<<" groups "<<z[1]<<" hits "<<z[2]<<" groupSaved "<<z[3]<<"\n";
}
#endif
