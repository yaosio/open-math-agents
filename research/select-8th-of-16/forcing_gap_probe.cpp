// Pattern-forcing upper bounds independent of selection rank:
// sort/partition recursively, or use a known outcome-symmetric opening.
// Lower bounds obtained by transferring whole problem V(n,k) through
// the forcing algorithm; published V values are exploratory inputs.
#define main fast_search_main
#include "fast_search.cpp"
#undef main
struct SymRow{P p;int t;};vector<SymRow> symRows[17];
void loadSymRows(){ifstream in("sym-oracle.bin",ios::binary);char buf[34];while(in.read(buf,34)){P p;p.n=(unsigned char)buf[0];p.k=0;int t=(unsigned char)buf[1];for(int i=0;i<p.n;i++)p.a[i]=(unsigned char)buf[2+2*i]|((unsigned char)buf[3+2*i]<<8);p.transpose();symRows[p.n].push_back({p,t});}for(auto&v:symRows)sort(v.begin(),v.end(),[](auto&a,auto&b){return a.t<b.t;});}
bool embRec(const P&p,const P&q,U left,array<U,16> cand){
 if(!left)return true;int i=-1,best=100;U all=0;
 for(U z=left;z;z&=z-1){int x=low(z);all|=cand[x];int c=pc(cand[x]);if(c<best){best=c;i=x;}}
 if(pc(all)<pc(left)||i<0)return false;
 U rest=left^bit(i);
 for(U z=cand[i];z;z&=z-1){int y=low(z);auto cc=cand;bool ok=true;
  for(U w=rest;w;w&=w-1){int k=low(w);cc[k]&=~bit(y);if(p.a[i]&bit(k))cc[k]&=q.a[y];if(p.b[i]&bit(k))cc[k]&=q.b[y];if(!cc[k]){ok=false;break;}}
  if(ok&&embRec(p,q,rest,cc))return true;
 }
 return false;
}
bool embedP(const P&p,const P&q){
 if(p.n!=q.n)return false;array<U,16>cand{};
 for(int i=0;i<p.n;i++){for(int j=0;j<q.n;j++)if(pc(p.a[i])<=pc(q.a[j])&&pc(p.b[i])<=pc(q.b[j]))cand[i]|=bit(j);if(!cand[i])return false;}
 return embRec(p,q,p.full(),cand);
}
vector<U> comps(const P&p,U S){vector<U>v;while(S){U q=bit(low(S)),C=q;S^=q;while(q){U a=0;for(U z=q;z;z&=z-1)a|=(p.a[low(z)]|p.b[low(z)])&S;C|=a;S^=a;q=a;}v.push_back(C);}return v;}
int treeSortUpper(int n){int t=0;for(int i=2;i<=n;i++)t+=bit_width(unsigned(i-1));return t;}
P rootP;array<int,65536>forceMemo;long long calls=0;
int forceCost(U S,int cap){
 int n=pc(S);if(n<=1)return 0;if(forceMemo[S]>=0)return forceMemo[S];calls++;
 auto cs=comps(rootP,S);int lower=n-int(cs.size());if(lower>cap)return 1000;
 if(cs.size()>1){int best=0;for(U C:cs){int v=forceCost(C,cap-best);if(v>=1000)return v;best+=v;}return forceMemo[S]=best;}
 // Connected pattern requires n-1 actual comparisons.
 int best=treeSortUpper(n);P p=rootP.induced(S,0);
 for(auto&r:symRows[n]){
  if(r.t>=best||r.t>cap)break;
  if(embedP(p,r.p)||embedP(p,r.p.dual())){best=r.t;break;}
 }
 if(best==n-1)return forceMemo[S]=best;
 // Force an ordinal decomposition by selecting a pivot, then recurse
 // on prescribed lower and upper blocks only. Selecting rank has known upper.
 for(int k=1;k<=n;k++){
  int price=(n==16&&min(k,n+1-k)==8)?29:table[n][min(k,n+1-k)-1];if(price>=best||price>cap)continue;
  auto process=[&](U LL,bool valid){
   U RR=p.full()^LL,mins=0;for(U z=RR;z;z&=z-1){int i=low(z);if(!(p.b[i]&RR))mins|=bit(i);}
   U L=0,R0=0;int i=0;for(U z=S;z;z&=z-1){int a=low(z);if(LL&bit(i))L|=bit(a);else R0|=bit(a);i++;}
   for(U z=mins;z;z&=z-1){int idx=low(z);int e=-1,j=0;for(U w=S;w;w&=w-1){if(j++==idx){e=low(w);break;}}
    U R=R0^bit(e);int l=forceCost(L,min(cap-price,best-price-1));if(l>=1000||price+l>=best)continue;
    int r=forceCost(R,min(cap-price-l,best-price-l-1));if(r>=1000)continue;
    best=min(best,price+l+r);
   }
  };
  visitIdealMasks(p,k-1,0,0,process);
 }
 // Cannot memoize an over-cap partial answer (we skipped some splits).
 if(best<=cap)forceMemo[S]=best;
 return best;
}
int main(){
 loadSymRows();ifstream in("weighted-graph-sample.txt");int sid,id,n,k,b,g,x;long long parents=0,groups=0,hits=0,hg=0,eligible=0;auto start=chrono::steady_clock::now();
 while(in>>sid>>id>>n>>k>>b>>g){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){in>>x;p.a[i]=x;}p.transpose();parents++;groups+=g;int B=table[n][min(k,n+1-k)-1];int cap=B-b-1;if(cap<0||n-int(comps(p,p.full()).size())>cap)continue;
  eligible++;rootP=p;forceMemo.fill(-1);int t=forceCost(p.full(),treeSortUpper(n));
  if(n>=15)cout<<"gap "<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<" "<<cap<<" "<<t<<endl;
  if(t<=cap){hits++;hg+=g;cout<<"hit "<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<" force "<<t<<" bound "<<B-t<<endl;}
 }
 cout<<"parents "<<parents<<" groups "<<groups<<" eligible "<<eligible<<" hits "<<hits<<" groupSaved "<<hg<<" calls "<<calls<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
