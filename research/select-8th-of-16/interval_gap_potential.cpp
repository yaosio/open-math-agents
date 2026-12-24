// Two additional exact token potentials. Even middle size, last bit
// fixed to the side of a terminal empty gap. Ordinary derivation
// follows the same move-pair injection as the odd-middle potential.
#define INTERVAL_LIB
#include "interval_potential.cpp"
uint64_t gapW[17][17];
void setupGap(){
 for(int i=1;i<=8;i++)for(int d=0;d<=16;d++)
  for(int j=0;2*(i+j)<=d;j++)gapW[i][d]+=choose_[i+j-1][i-1]*choose_[d][2*(i+j)];
}
uint64_t gapAfter(const P&p){
 uint64_t v=0;
 for(int i=0;2*i<=p.k;i++){
  auto process=[&](U L,bool){
   if(i==0){v++;return;}
   U R=p.full()^L;int d=0;for(U z=R;z;z&=z-1)if(!(p.b[low(z)]&R))d++;
   v+=gapW[i][d];
  };
  visitIdealMasks(p,p.k-2*i,0,0,process);
 }
 return v;
}
int main(int argc,char**argv){
 setup_interval();setupGap();
 if(argc>1&&string(argv[1])=="audit"){
  for(int n:{5,7,9,13,15,16}){P p;p.n=n;p.k=(n+1)/2;cout<<n<<" k "<<p.k<<" odd "<<interval(p)<<" after "<<gapAfter(p)<<" before "<<gapAfter(p.dual())<<"\n";}
  return 0;
 }
 int sid,id,n,k,b,g,x;long long parents=0,groups=0,hit=0,hg=0,newHit=0,newG=0,improve=0,depthImprove=0;uint64_t maxGain=0;auto t=chrono::steady_clock::now();
 while(cin>>sid>>id>>n>>k>>b>>g){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){cin>>x;p.a[i]=x;}p.transpose();parents++;groups+=g;
  auto old=interval(p),a=gapAfter(p),d=gapAfter(p.dual()),v=max({old,a,d});maxGain=max(maxGain,v-old);
  improve+=v>old;depthImprove+=bit_width(v-1)>bit_width(old-1);bool win=v>(1ull<<b);
  if(win){hit++;hg+=g;if(old<=(1ull<<b)){newHit++;newG+=g;cout<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<" "<<old<<" "<<a<<" "<<d<<"\n";}}
 }
 cerr<<"parents "<<parents<<" groups "<<groups<<" hit "<<hit<<" saved "<<hg<<" newHit "<<newHit<<" newG "<<newG<<" improve "<<improve<<" depthImprove "<<depthImprove<<" maxGain "<<maxGain<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
