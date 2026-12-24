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
// Forceable tree thresholds (positive constructions from Astra).
struct TreeInfo{string shape;int size=1,threshold=1;bool star=true;};
TreeInfo treeInfo(const vector<vector<int>>&children,int x){
 vector<TreeInfo>nonleaf;vector<string>sh;int size=1;bool star=true;
 for(int y:children[x]){auto a=treeInfo(children,y);size+=a.size;sh.push_back(a.shape);if(a.size>1){nonleaf.push_back(a);star=false;}}
 sort(sh.begin(),sh.end());string shape="(";for(auto&t:sh)shape+=t;shape+=")";
 int f=1000;
 if(nonleaf.empty())f=size;
 else {
  bool same=true;for(auto&a:nonleaf)if(a.shape!=nonleaf[0].shape)same=false;
  if(same&&nonleaf[0].threshold<1000)f=max(size,int(nonleaf.size()+1)*nonleaf[0].threshold);
  bool allstar=true;map<int,int>counts;for(auto&a:nonleaf){allstar&=a.star;counts[a.size]++;}
  if(allstar&&counts.size()==2&&counts.rbegin()->second==1){
   int ss=counts.rbegin()->first,t=counts.begin()->first,k=counts.begin()->second;
   int m=ss/t,b=ss%t;f=min(f,max(size,max(2*ss,(k+m+1)*t+min(2*b,t))));
  }
 }
 return {shape,size,f,star};
}
int rootedForce(const P&p){
 if(p.n<=1)return 0;
 int root=-1;vector<vector<int>>children(p.n);
 for(int i=0;i<p.n;i++){
  U preds=p.b[i],covers=0;
  for(U z=preds;z;z&=z-1){int j=low(z);if(!(p.a[j]&preds))covers|=bit(j);}
  if(!covers){if(root!=-1)return 1000;root=i;}
  else{if(pc(covers)!=1)return 1000;children[low(covers)].push_back(i);}
 }
 if(root<0)return 1000;auto v=treeInfo(children,root);
 return v.size==p.n&&v.threshold<=p.n?p.n-1:1000;
}
int forceExtended(P p,int cap,bool allowStrip=true){
 if(cap<0)return 1000;if(p.n<=1)return 0;
 auto cs=comps(p,p.full());int lower=p.n-int(cs.size());if(lower>cap)return 1000;
 if(cs.size()>1){int v=0;for(U c:cs){int t=forceExtended(p.induced(c,0),cap-v,allowStrip);if(t>=1000)return 1000;v+=t;}return v;}
 int best=min(rootedForce(p),rootedForce(p.dual()));if(best==p.n-1)return best;
 if(allowStrip){
  P q=p;int ec=0;
  for(;;){
   bool done=false;
   for(int x=0;x<q.n&&!done;x++)if(!q.b[x])for(U z=q.a[x];z;z&=z-1){
    int y=low(z);if(!q.a[y]&&!(q.a[x]&q.b[y])){q.a[x]&=~bit(y);q.transpose();ec++;done=true;break;}
   }
   if(!done||ec>cap)break;
  }
  if(ec>0&&ec<=cap){
   int fc=forceExtended(q,cap-ec,false);
   if(fc<1000)best=min(best,ec+fc);
  }
 }
 rootP=p;forceMemo.fill(-1);best=min(best,forceCost(p.full(),min(cap,best-1)));
 return best;
}
int main(int argc,char**argv){
 loadSymRows();ifstream in(argc>1?argv[1]:"weighted-graph-sample.txt");int sid,id,n,k,b,g,x;long long parents=0,groups=0,fullHits=0,rows=0,verts=0;auto start=chrono::steady_clock::now();
 while(in>>sid>>id>>n>>k>>b>>g){P p;p.n=n;p.k=k;for(int i=0;i<n;i++){in>>x;p.a[i]=x;}p.transpose();if(!g)continue;parents++;groups+=g;
  int B=table[n][min(k,n+1-k)-1];int cap=B-b-1;
  if(cap>=0&&forceExtended(p,cap)<=cap){fullHits++;cout<<"full "<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<endl;continue;}
  U good=0;vector<pair<int,int>> witnesses;
  for(int v=0;v<n;v++){
   if(!p.a[v]&&k<n){int L=table[n-1][min(k,n-k)-1];int c=L-b;P q=p.induced(p.full()^bit(v),k);if(c>=0){int t=forceExtended(q,c);if(t<=c){good|=bit(v);witnesses.push_back({v,t});continue;}}}
   if(!p.b[v]&&k>1){int j=k-1;int L=table[n-1][min(j,n-j)-1];int c=L-b;P q=p.induced(p.full()^bit(v),j);if(c>=0){int t=forceExtended(q,c);if(t<=c){good|=bit(v);witnesses.push_back({v,t});}}}
  }
  if(good){rows++;verts+=pc(good);cout<<"row "<<sid<<" "<<id<<" "<<n<<" "<<k<<" "<<b<<" "<<g<<" "<<good;for(auto[v,t]:witnesses)cout<<" "<<v<<":"<<t;cout<<endl;}
 }
 cout<<"parents "<<parents<<" groups "<<groups<<" full "<<fullHits<<" rowParents "<<rows<<" vertices "<<verts<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
