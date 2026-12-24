// Compute all child FG/dual/compatible/KEY values from parent rank partitions.
// The formulas use comparability closure; only initially incomparable pairs.
// Screen against independent direct child staticlb before using the result.
#define main fast_search_main
#include "fast_search.cpp"
#undef main
struct ChildBound{H fg=0,fd=0,C=0;int key=0;};
using Scores=array<ChildBound,256>;
Scores aggregate(const P&p){
 Scores out{};unsigned full=p.full();
 vector<pair<int,int>>pairs;for(int x=0;x<p.n;x++)for(int y=0;y<p.n;y++)if(x!=y&&!((p.a[x]|p.b[x])&bit(y)))pairs.push_back({x,y});
 auto process=[&](U L,bool valid){
  U R=full^L,mins=0,maxs=0;
  for(U z=L;z;z&=z-1){int i=low(z);if(!valid&&(p.b[i]&R))return;if(!(p.a[i]&L))maxs|=bit(i);}
  for(U z=R;z;z&=z-1){int i=low(z);if(!(p.b[i]&R))mins|=bit(i);}
  int b=pc(mins)-1;assert(b>=0);
  for(auto[x,y]:pairs){
    if(L&bit(x))out[16*x+y].fg+=1ULL<<b;
    else if(!(L&bit(y))){int bb=b-int(bool(mins&bit(y)));assert(bb>=0);out[16*x+y].fg+=1ULL<<bb;}
  }
  for(U z=mins;z;z&=z-1){
    int i=low(z);U rest=maxs&~p.b[i],A=L|bit(i),ma=rest|bit(i);int a=pc(rest);
    bool first=(unsigned(rest)>>i)==0;
    for(auto[x,y]:pairs){
      auto &t=out[16*x+y];bool ax=A&bit(x),ay=A&bit(y),lx=L&bit(x),ly=L&bit(y);
      if(first){
       if(!ay)t.fd+=1ULL<<a;
       else if(ax){int aa=a-int(bool(ma&bit(x)));assert(aa>=0);t.fd+=1ULL<<aa;}
      }
      int cx=lx?0:x==i?1:2,cy=ly?0:y==i?1:2;
      if(cx<=cy){
        t.C++;
        int aa=a-int(ax&&ay&&bool(ma&bit(x)));
        int bb=b-int(!lx&&!ly&&bool(mins&bit(y)));
        assert(aa>=0&&bb>=0);
        t.key=max(t.key,aa+bb);
      }
    }
  }
 };
 // Parent down-set enumeration via implication-pruned enumeration.
 visitIdealMasks(p,p.k-1,0,0,process);
 return out;
}
int score(ChildBound t){assert(t.fg+t.fd>=t.C&&t.fg+t.fd-t.C>0);return max(t.key,int(bit_width(t.fg+t.fd-t.C-1)));}
int main(int argc,char**argv){
 ifstream in("weighted-graph-sample.txt");int sid,id,n,k,b,g,x;long long parents=0,groups=0,hits=0,hg=0,checks=0,baseHit=0;auto start=chrono::steady_clock::now();
 int rate=argc>1?stoi(argv[1]):1,rows=0;
 while(in>>sid>>id>>n>>k>>b>>g){
  P p;p.n=n;p.k=k;for(int i=0;i<n;i++){in>>x;p.a[i]=x;}p.transpose();rows++;if(rows%rate)continue;
  parents++;groups+=g;
  if(staticlb(p)>b){baseHit++;continue;}
  auto out=aggregate(p);bool hard=true;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(!((p.a[i]|p.b[i])&bit(j))){
   int a=score(out[16*i+j]),c=score(out[16*j+i]);
   if(parents<=100){
      int aa=staticlb(p.child(i,j)),cc=staticlb(p.child(j,i));
      if(a!=aa||c!=cc){cerr<<"FAIL "<<sid<<" "<<id<<" "<<i<<" "<<j<<" aggregate "<<a<<" "<<c<<" direct "<<aa<<" "<<cc<<endl;return 2;}checks+=2;
   }
   if(a<b&&c<b)hard=false;
  }
  if(hard){hits++;hg+=g;cout<<"hit "<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<endl;}
 }
 cout<<"parents "<<parents<<" groups "<<groups<<" base "<<baseHit<<" entire firstmove static hits "<<hits<<" groupSaved "<<hg<<" audit checks "<<checks<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
