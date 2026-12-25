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
vector<Row> minimal_fast2(Reach const&R,int e,vector<Row>const&r){
 static vector<Reach> rr(730);static array<int,1<<14>idx;
 if(rr.size()<r.size())rr.resize(r.size());
 vector<int>valid(r.size());vector<U>allowed(r.size());vector<Row>v;
 auto allow=[&](Reach const&S){U a=0,m=OLD[e];while(m){int u=first(m);m&=m-1;if(S[u]&bit(u^(1<<(e/2))))a|=bit(u);}return a;};
 // Input may itself be a prefiltered family, but all subsets must exist
 // for the downward-closed generation. Use the complete row catalogue
 // when called with a filtered list, then intersect afterwards.
 int complete=1;for(int j=1;j<n;j++)complete*=3;complete++;if(r.size()!=size_t(complete)){
  auto all=rows(e);auto x=minimal_fast2(R,e,all);vector<Row>out;
  unordered_set<uint16_t>S;for(auto a:r)S.insert(a.guard);
  for(auto a:x)if(S.count(a.guard))out.push_back(a);
  return out;
 }
 for(int z=0;z<(int)r.size();z++)idx[r[z].guard]=z;
 for(int z=0;z<(int)r.size();z++){
  auto a=r[z];
  if(!a.guard){rr[z]=R;allowed[z]=allow(R);valid[z]=1;v.push_back(a);continue;}
  if(a.guard==(1<<(e^1))){bool dom=false;for(int j=0;j<z;j++)if(valid[j]&&!(a.mask&~allowed[j])){dom=true;break;}if(!dom){rr[z]=extend(R,e,a.mask);allowed[z]=allow(rr[z]);valid[z]=1;v.push_back(a);}continue;}
  bool skip=false;int g=a.guard;
  while(g){int l=__builtin_ctz(g);g&=g-1;int parent=idx[a.guard^(1<<l)];if(!valid[parent]||!(a.mask&~allowed[parent])){skip=true;break;}}
  if(skip)continue;
  int l=__builtin_ctz(a.guard);auto S=extend(rr[idx[a.guard^(1<<l)]],e,T[l]&OLD[e]);
  rr[z]=S;allowed[z]=allow(S);valid[z]=1;v.push_back(a);
 }
 return v;
}
long long centers=0,skips=0;
int threshold(Mask const&g,int target,int&source,U pending){
 U covered[128]{};int best=0;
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

long long leaf=0,branch=0,allcovered=0,sourcecovers=0,reuses=0;
struct Solver{
 Node base;Mask M;Reach Rmax;vector<int> es;vector<vector<Row>> cat;
 int best=0,mode=1;bool found=false;vector<unordered_map<string,vector<Row>>> cache;
 void report(Node const&S,Mask const&Q,int start){int D[128];int v=distances(Q,start,D);assert(v>=L);int g=0;while(D[g]!=v)g++;Node conv;for(int e=0;e<2*n;e++)for(int p=0;p<2*n;p++)if(S.a[e]>>p&1)add(conv,p^(start>>(p/2)&1),e^(start>>(e/2)&1));output(conv,g^start,v);found=true;}
 void rec(int d,Node const&S,Mask const&Q,Reach const&R,U pending){
  if(found)return;branch++;
  if(d==(int)es.size()){leaf++;int start=-1,val=threshold(Q,L,start,pending);best=max(best,val);if(val>=L)report(S,Q,start);return;}
  // Every possible completion is contained in the graph used to construct
  // Rmax. If its reachable target set already equals the partial graph's
  // and all distances from this source are short, no continuation can be long.
  if(mode==2||mode==4){
   U q=pending;while(q){int u=first(q);q&=q-1;if(R[u]!=Rmax[u])continue;int D[128],val=distances(Q,u,D);best=max(best,val);if(val>=L){report(S,Q,u);return;}pending&=~bit(u);sourcecovers++;}
   if(!pending){allcovered++;return;}
  }
  int e=es[d];const vector<Row>*rows=&cat[d];vector<Row> temp;
  if(mode>=1&&d){
   auto sigR=sig(R);auto&c=cache[d];auto it=c.find(sigR);
   if(it!=c.end()){rows=&it->second;reuses++;}
   else{temp=mode>=3?minimal_fast2(R,e,cat[d]):minimal_fast(R,e,cat[d]);if(c.size()<4096){it=c.emplace(move(sigR),move(temp)).first;rows=&it->second;}else rows=&temp;}
  }
  for(auto a:*rows){auto newS=S;newS.a[e]=a.guard;auto newQ=Q;newQ[e]=a.mask;
   // No transitive closure needed at the leaf.
   if(d+1==(int)es.size())rec(d+1,newS,newQ,R,pending);
   else rec(d+1,newS,newQ,extend(R,e,a.mask),pending);
   if(found)return;
  }
 }
};

int main(){
 mt19937 rng(197);int checks=0,rowschecked=0;
 for(int t=0;t<20;t++){init(7);Node A;for(int e=0;e<14;e++){auto r=rows(e);if(t%2)A.a[e]=r[rng()%r.size()].guard;else for(int j=0;j<2;j++){int p=rng()%14;if(p!=e)add(A,p,e);}}
 int e=rng()%14,f=rng()%14;if(e==f){t--;continue;}A.a[e]=A.a[f]=0;auto M=masks(A);auto R=reach(M);auto X=rows(e),Y=rows(f);
 auto a=minimal(R,e,X),b=minimal_fast2(R,e,X);assert(a.size()==b.size());for(int v=0;v<(int)a.size();v++)assert(a[v].guard==b[v].guard);checks++;rowschecked+=X.size();
 auto y=minimal(R,f,Y);for(int k=0;k<5;k++){auto z=a[rng()%a.size()];auto R2=extend(R,e,z.mask);auto p=minimal(R2,f,y),q=minimal_fast2(R2,f,y);assert(p.size()==q.size());for(int i=0;i<(int)p.size();i++)assert(p[i].guard==q[i].guard);checks++;rowschecked+=y.size();}
 // Random direct independent closure comparisons.
 for(int k=0;k<10;k++){auto z=X[rng()%X.size()];auto Q=M;Q[e]=z.mask;assert(reach(Q)==extend(R,e,z.mask));}
 }
 cout<<"N7 direct antichain and conditional antichain controls "<<checks<<" lists "<<rowschecked<<" rows; 200 exact independent closure checks pass"<<endl;
}
