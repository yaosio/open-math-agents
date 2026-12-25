// Exact two-signed-effect-row replacement with reachability dominance.
// If A subset B and R(A)=R(B) in a fixed base, that equality remains
// after any common added edges, and distances in B cannot exceed A.
// Retain inclusion-minimal enabled guards per single-row reach signature.
#define main prefix_main
#include "prefix_collect.cpp"
#undef main
using Reach=array<U,128>;
struct Row{uint16_t guard;U mask;};
vector<Row> rows(int e){
 vector<Row>r;int k=1;for(int i=0;i<n-1;i++)k*=3;
 for(int z=0;z<k;z++){int t=z;Row a{0,0};for(int j=0;j<n;j++)if(j!=e/2){int v=t%3;t/=3;if(v){int p=2*j+v-1;a.guard|=1<<p;a.mask|=T[p];}}a.mask&=OLD[e];r.push_back(a);}
 r.push_back({uint16_t(1<<(e^1)),OLD[e]});
 sort(r.begin(),r.end(),[](Row a,Row b){int x=pop(a.mask),y=pop(b.mask);return x!=y?x<y:a.guard<b.guard;});
 return r;
}
Reach reach(Mask const&m){Reach R{};for(int s=0;s<N;s++){U f=bit(s),v=f;while((f=step(f,m)&~v))v|=f;R[s]=v;}return R;}
void insert(Reach&R,int u,int v){if(R[u]&bit(v))return;U t=R[v],p=bit(u);for(int x=0;x<N;x++)if(R[x]&p)R[x]|=t;}
Reach extend(Reach R,int e,U a){while(a){int u=first(a);a&=a-1;insert(R,u,u^(1<<(e/2)));}return R;}
string sig(Reach const&R){return string((char*)R.data(),N*sizeof(U));}
vector<Row> minimal(Reach const&R,int e,vector<Row>const&r,bool control=false){
 unordered_map<string,vector<Row>>seen;vector<Row>v;
 for(auto a:r){auto S=extend(R,e,a.mask);auto&z=seen[sig(S)];bool dom=false;for(auto b:z)if((a.mask&b.mask)==b.mask){dom=true;break;}
  if(!dom){z.push_back(a);v.push_back(a);}
 }
 return v;
}
// For non-tautological OR rows, mask inclusion is literal-set inclusion.
// If removing any literal preserves reachability, every superset is
// nonminimal. Therefore only extend sets whose every immediate subset
// survived; reuse the closure of one parent.
vector<Row> minimal_fast(Reach const&R,int e,vector<Row>const&r){
 static vector<Reach> rr(730);static array<int,1<<14>idx;
 if(rr.size()<r.size())rr.resize(r.size());
 vector<int>valid(r.size());vector<Row>v;
 // Input may itself be a prefiltered family, but all subsets must exist
 // for the downward-closed generation. Use the complete row catalogue
 // when called with a filtered list, then intersect afterwards.
 int complete=1;for(int j=1;j<n;j++)complete*=3;complete++;if(r.size()!=size_t(complete)){
  auto all=rows(e);auto x=minimal_fast(R,e,all);vector<Row>out;
  unordered_set<uint16_t>S;for(auto a:r)S.insert(a.guard);
  for(auto a:x)if(S.count(a.guard))out.push_back(a);
  return out;
 }
 for(int z=0;z<(int)r.size();z++)idx[r[z].guard]=z;
 for(int z=0;z<(int)r.size();z++){
  auto a=r[z];
  if(!a.guard){rr[z]=R;valid[z]=1;v.push_back(a);continue;}
  if(a.guard==(1<<(e^1))){auto S=extend(R,e,a.mask);bool dom=false;for(int j=0;j<z;j++)if(valid[j]&&rr[j]==S){dom=true;break;}if(!dom){rr[z]=S;valid[z]=1;v.push_back(a);}continue;}
  bool skip=false;int g=a.guard;
  while(g){int l=__builtin_ctz(g);g&=g-1;if(!valid[idx[a.guard^(1<<l)]]){skip=true;break;}}
  if(skip)continue;
  int l=__builtin_ctz(a.guard);auto S=extend(rr[idx[a.guard^(1<<l)]],e,T[l]&OLD[e]);
  g=a.guard;while(g){int l=__builtin_ctz(g);g&=g-1;if(rr[idx[a.guard^(1<<l)]]==S){skip=true;break;}}
  if(!skip){rr[z]=S;valid[z]=1;v.push_back(a);}
 }
 return v;
}
long long centers=0,skips=0;
int threshold(Mask const&g,int target,int&source){
 U pending=full,covered[128]{};int best=0;
 while(pending){int s=first(pending);U f=bit(s),seen=f;int d=0;while((f=step(f,g)&~seen)){seen|=f;d++;}centers++;best=max(best,d);if(d>=target){source=s;return d;}
  int cap=target-1-d;U back=bit(s),bf=back;for(int t=0;t<cap;t++){bf=step(bf,g,true)&~back;if(!bf)break;back|=bf;}
  U cut=pending&seen&back;
  if(pop(seen)>=N-target)cut=pending&back;
  else{U q=pending&back&~cut;while(q){int x=first(q);q&=q-1;covered[x]|=seen;if(pop(covered[x])>=N-target||(covered[x]&bit(x)))cut|=bit(x);}}
  skips+=pop(cut)-1;pending&=~cut;
 }
 return best;
}
void init(int m){n=m;N=1<<n;full=N==128?~U(0):bit(N)-1;fill(T,T+14,0);for(int p=0;p<2*n;p++)for(int u=0;u<N;u++)if((u>>(p/2)&1)==p%2)T[p]|=bit(u);for(int e=0;e<2*n;e++)OLD[e]=T[e^1];}
int main(int argc,char**argv){
 if(string(argv[1])=="control"){
  mt19937 rng(17);int checked=0,dom=0;
  for(int trial=0;trial<100;trial++){init(3);Node A;for(int e=0;e<2*n;e++){auto r=rows(e);A.a[e]=r[rng()%r.size()].guard;}
   int e=rng()%(2*n),f=rng()%(2*n);if(e==f){trial--;continue;}auto M=masks(A);M[e]=M[f]=0;auto R=reach(M);auto x=rows(e),y=rows(f),X=minimal(R,e,x),Y=minimal(R,f,y);
   auto FX=minimal_fast(R,e,x),FY=minimal_fast(R,f,y);
   assert(FX.size()==X.size()&&FY.size()==Y.size());
   for(int t=0;t<(int)X.size();t++)assert(FX[t].guard==X[t].guard);
   for(auto a:X){auto ext=extend(R,e,a.mask);auto d=minimal(ext,f,Y),q=minimal_fast(ext,f,Y);assert(d.size()==q.size());for(int t=0;t<(int)d.size();t++)assert(d[t].guard==q[t].guard);}
   int m1=0,m2=0;for(auto a:x)for(auto b:y){auto Q=M;Q[e]=a.mask;Q[f]=b.mask;int d[128];int maxd=0;for(int s=0;s<N;s++)maxd=max(maxd,distances(Q,s,d));m1=max(m1,maxd);checked++;
    // Independent direct closure checks and explicit matching dominance.
    bool ok=false;for(auto aa:X)if((aa.mask&a.mask)==aa.mask)for(auto bb:Y)if((bb.mask&b.mask)==bb.mask){auto q=M;q[e]=aa.mask;q[f]=bb.mask;if(reach(q)==reach(Q)){ok=true;break;}}assert(ok);
   }
   for(auto a:X)for(auto b:Y){auto Q=M;Q[e]=a.mask;Q[f]=b.mask;int d[128];for(int s=0;s<N;s++)m2=max(m2,distances(Q,s,d));}
   assert(m1==m2);dom+=x.size()*y.size()-X.size()*Y.size();
  }cout<<"independent controls "<<checked<<" pair graphs, dominated "<<dom<<" all exact maxima agree\n";return 0;
 }
 init(7);L=51;Node A;ifstream f(argv[1]);int p,e;while(f>>p>>e)add(A,p,e);
 int begin=argc>2?atoi(argv[2]):0,end=argc>3?atoi(argv[3]):91,mode=argc>4?atoi(argv[4]):1;int ix=0;long long raw=0,tested=0;int best=0;auto t0=chrono::steady_clock::now();
 for(int i=0;i<14;i++)for(int j=i+1;j<14;j++,ix++)if(ix>=begin&&ix<end){auto B=A;B.a[i]=B.a[j]=0;auto M=masks(B);auto R=reach(M);auto x=rows(i),y=rows(j);auto X=mode>=3?minimal_fast(R,i,x):mode?minimal(R,i,x):x,Y=mode>=3?minimal_fast(R,j,y):mode?minimal(R,j,y):y;
  long long count=0;raw+=(long long)x.size()*y.size();
  int local=0;for(auto a:X){auto Y2=mode==4?minimal_fast(extend(R,i,a.mask),j,Y):mode==2?minimal(extend(R,i,a.mask),j,Y):Y;for(auto b:Y2){auto Q=M;Q[i]=a.mask;Q[j]=b.mask;int start=-1,d=threshold(Q,L,start);count++;local=max(local,d);if(d>=L){auto S=B;S.a[i]=a.guard;S.a[j]=b.guard;int D[128];int v=distances(Q,start,D);int g=0;while(D[g]!=v)g++;Node conv;for(int e=0;e<14;e++)for(int p=0;p<14;p++)if(S.a[e]>>p&1)add(conv,p^(start>>(p/2)&1),e^(start>>(e/2)&1));output(conv,g^start,v);return 0;}}}
  best=max(best,local);tested+=count;cout<<"PAIR "<<ix<<" effects "<<i<<","<<j<<" rows "<<X.size()<<","<<Y.size()<<" tested "<<count<<" best observed "<<local<<" total "<<tested<<" centers "<<centers<<" skips "<<skips<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"DONE raw "<<raw<<" tested "<<tested<<" observed best "<<best<<" centers "<<centers<<" skips "<<skips<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
