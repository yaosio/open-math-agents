#include<bits/stdc++.h>
using namespace std;using V=vector<int16_t>;using H=vector<V>;using Sig=vector<V>;struct Hv{size_t operator()(const V&a)const{size_t h=0;for(int x:a)h=h*1315423911u+(uint16_t)x+1;return h;}};struct Hs{size_t operator()(const Sig&s)const{size_t h=0;for(auto&v:s)h=h*1000003+Hv{}(v);return h;}};unordered_map<Sig,H,Hs>cache;long long pairtrials=0,joins=0;int M=82;chrono::steady_clock::time_point deadline;
const H&solve(const Sig&s){auto it=cache.find(s);if(it!=cache.end())return it->second;if(cache.size()>1200)throw runtime_error("cache cap");int n=s.size();H out;if(n==1){out.push_back(V{(int16_t)M});return cache.emplace(s,move(out)).first->second;}
 if(n<=16){int half=n/2;Sig lo(s.begin(),s.begin()+half);const H&older=solve(lo);for(auto&h:older){
  vector<H>layers;for(int i=half;i<n;i++){H v;for(int x:s[i])v.push_back(V{(int16_t)x});layers.push_back(move(v));}
  int step=1;while(step<half){V bound(2*step);for(int j=0;j<2*step;j++)for(int i=j;i<half;i+=2*step)bound[j]+=h[i];vector<H>newl;
   for(int i=0;i<(int)layers.size();i+=2){H r;for(auto&a:layers[i])for(auto&b:layers[i+1]){V q(2*step);bool ok=true;for(int j=0;j<step;j++){int x=a[j]+b[j],y=a[j]-b[j];if(abs(x)>2*bound[j]||abs(y)>2*bound[j+step]||(x-2*bound[j])%4||(y-2*bound[j+step])%4){ok=false;break;}q[j]=x/2;q[j+step]=y/2;}if(ok)r.push_back(move(q));}newl.push_back(move(r));}
   layers=move(newl);step*=2;if(any_of(layers.begin(),layers.end(),[](const H&v){return v.empty();}))break;
  }
  if(step==half)for(auto&b:layers[0]){V q(n);bool ok=true;for(int j=0;j<half;j++){if(abs(b[j])>h[j]||(b[j]-h[j])%2){ok=false;break;}q[j]=(h[j]+b[j])/2;q[j+half]=(h[j]-b[j])/2;}if(ok)out.push_back(move(q));if(out.size()>500000)throw runtime_error("hist cap");}
 }}else{int k=n/4;Sig a(s.begin(),s.begin()+2*k),b(s.begin(),s.begin()+k),c=b;b.insert(b.end(),s.begin()+2*k,s.begin()+3*k);c.insert(c.end(),s.begin()+3*k,s.end());
 const H&A=solve(a);if(A.empty())return cache.emplace(s,move(out)).first->second;const H&B=solve(b);if(B.empty())return cache.emplace(s,move(out)).first->second;const H&C=solve(c);if(C.empty())return cache.emplace(s,move(out)).first->second;
 using G=unordered_map<V,vector<const V*>,Hv>;auto group=[&](const H&L){G g;for(auto&v:L){V t(k);for(int i=0;i<k;i++)t[i]=v[i]+v[i+k];g[t].push_back(&v);}return g;};G aa=group(A),bb=group(B),cc=group(C);
 for(auto&[t,aa0]:aa){if(chrono::steady_clock::now()>deadline)throw runtime_error("time cap");auto ib=bb.find(t),ic=cc.find(t);if(ib==bb.end()||ic==cc.end())continue;auto&bb0=ib->second;auto&cc0=ic->second;
  unordered_map<uint64_t,vector<const V*>>cp;for(auto*c0:cc0){uint64_t z=0;for(int j=0;j<k;j++)z|=uint64_t((*c0)[j]&1)<<j;cp[z].push_back(c0);}
  for(auto*a0:aa0)for(auto*b0:bb0){pairtrials++;V lo(k),hi(k);uint64_t par=0;for(int j=0;j<k;j++){lo[j]=abs(t[j]-(*a0)[j]-(*b0)[j]);hi[j]=t[j]-abs((*a0)[j]-(*b0)[j]);par|=uint64_t(lo[j]&1)<<j;}
   auto it=cp.find(par);if(it==cp.end())continue;for(auto*c0:it->second){joins++;bool ok=true;for(int j=0;j<k;j++)if((*c0)[j]<lo[j]||(*c0)[j]>hi[j]){ok=false;break;}if(!ok)continue;V q(n);for(int j=0;j<k;j++){int f=((*a0)[j]+(*b0)[j]+(*c0)[j]-t[j])/2;q[j]=f;q[j+k]=(*b0)[j]-f;q[j+2*k]=(*a0)[j]-f;q[j+3*k]=t[j]-(*a0)[j]-(*b0)[j]+f;}out.push_back(move(q));if(out.size()>500000)throw runtime_error("hist cap");}
  }
 }
 }
 sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return cache.emplace(s,move(out)).first->second;
}
Sig signature(vector<int>b,int gamma){vector<int>v={0};for(int x:b){int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^x);}Sig s;for(int i=0;i<(int)v.size();i++){if(!i){s.push_back(V{82});continue;}int w=v[i],k=__builtin_popcount(w);k=min(k,11-k);int x=11-2*k,g=__builtin_parity(w&gamma);V r;for(int W=0;W<=16;W+=2)if(W%4==(g?0:2)){int z=(W*W-2*x*x-46)/2;if(abs(z)<=82)r.push_back(z);}s.push_back(r);}return s;}

bool exists(const Sig&s){int n=s.size();if(n<=16)return !solve(s).empty();int k=n/4;Sig a(s.begin(),s.begin()+2*k),b(s.begin(),s.begin()+k),c=b;b.insert(b.end(),s.begin()+2*k,s.begin()+3*k);c.insert(c.end(),s.begin()+3*k,s.end());
 const H&A=solve(a);if(A.empty())return false;const H&B=solve(b);if(B.empty())return false;const H&C=solve(c);if(C.empty())return false;
 using G=unordered_map<V,vector<const V*>,Hv>;auto group=[&](const H&L){G g;for(auto&v:L){V t(k);for(int i=0;i<k;i++)t[i]=v[i]+v[i+k];g[t].push_back(&v);}return g;};G aa=group(A),bb=group(B),cc=group(C);
 for(auto&[t,aa0]:aa){if(chrono::steady_clock::now()>deadline)throw runtime_error("time cap");auto ib=bb.find(t),ic=cc.find(t);if(ib==bb.end()||ic==cc.end())continue;auto&bb0=ib->second;auto&cc0=ic->second;
  unordered_map<uint64_t,vector<const V*>>cp;for(auto*c0:cc0){uint64_t z=0;for(int j=0;j<k;j++)z|=uint64_t((*c0)[j]&1)<<j;cp[z].push_back(c0);}
  for(auto*a0:aa0)for(auto*b0:bb0){V lo(k),hi(k);uint64_t par=0;for(int j=0;j<k;j++){lo[j]=abs(t[j]-(*a0)[j]-(*b0)[j]);hi[j]=t[j]-abs((*a0)[j]-(*b0)[j]);par|=uint64_t(lo[j]&1)<<j;}
   auto it=cp.find(par);if(it==cp.end())continue;for(auto*c0:it->second){bool ok=true;for(int j=0;j<k;j++)if((*c0)[j]<lo[j]||(*c0)[j]>hi[j]){ok=false;break;}if(ok)return true;}
  }
 }return false;}
int rankGF2(vector<int>v){int b[11]={},r=0;for(int x:v)while(x){int j=31-__builtin_clz(x);if(b[j])x^=b[j];else{b[j]=x;r++;break;}}return r;}

using U128=__uint128_t;using I128=__int128_t;int nn,E[10][10];U128 best;int ds[4]={28,52,68,76};
int edge(U128 x,int i,int j){if(i<j)swap(i,j);return int((x>>(2*(i*(i-1)/2+j)))&3);}
void decode(U128 x,int m){nn=m;memset(E,0,sizeof E);for(int i=0;i<m;i++)for(int j=0;j<i;j++)E[i][j]=E[j][i]=edge(x,i,j);}
U128 enc(vector<int>v){U128 x=0;for(int i=0;i<nn;i++)for(int j=0;j<i;j++)x|=U128(E[v[i]][v[j]])<<(2*(i*(i-1)/2+j));return x;}
void canonRec(vector<int>cells){bool ch=true;while(ch){ch=false;vector<int>next;for(int C:cells){map<vector<int>,int>g;for(int x=0;x<nn;x++)if(C>>x&1){vector<int>s;for(int c:cells){int k[4]={};for(int y=0;y<nn;y++)if(c>>y&1)k[E[x][y]]++;for(int j=1;j<4;j++)s.push_back(k[j]);}g[s]|=1<<x;}if(g.size()>1)ch=true;for(auto &[s,c]:g)next.push_back(c);}cells=move(next);}
 int k=-1;for(int j=0;j<(int)cells.size();j++)if(__builtin_popcount(cells[j])>1){k=j;break;}if(k<0){vector<int>v;for(int c:cells)v.push_back(__builtin_ctz(c));best=min(best,enc(v));return;}int C=cells[k];vector<int>seen;for(int x=0;x<nn;x++)if(C>>x&1){bool twin=false;for(int y:seen){bool same=true;for(int z=0;z<nn;z++)if(z!=x&&z!=y&&E[x][z]!=E[y][z]){same=false;break;}if(same){twin=true;break;}}if(twin)continue;seen.push_back(x);auto p=cells;p[k]=1<<x;p.insert(p.begin()+k+1,C^(1<<x));canonRec(move(p));}}
U128 canonical(U128 x,int m){decode(x,m);best=~U128(0);canonRec({(1<<m)-1});return best;}
bool psd(U128 x,int m){I128 A[10][10]={};for(int i=0;i<m;i++){A[i][i]=82;for(int j=0;j<i;j++)A[i][j]=A[j][i]=82-2*ds[edge(x,i,j)];}I128 prev=1;for(int k=0;k<m;k++){I128 p=A[k][k];if(p<0)return false;if(!p){for(int j=k+1;j<m;j++)if(A[k][j])return false;continue;}for(int i=k+1;i<m;i++)for(int j=i;j<m;j++){I128 v=p*A[i][j]-A[i][k]*A[j][k];assert(v%prev==0);A[i][j]=A[j][i]=v/prev;}prev=p;}return true;}
bool constraints(U128 x,int m){bool high76=false;int nHigh=0;for(int i=0;i<m;i++){int h=0,lo=-1;bool mixed=false,has76=false;for(int j=0;j<m;j++)if(i!=j){int e=edge(x,i,j);if(e>=2)h++,has76|=e==3;else{if(lo<0)lo=e;else if(lo!=e)mixed=true;}}if(h>1||(has76&&mixed))return false;nHigh+=h;high76|=has76;}if(high76&&nHigh>2)return false;
 for(int i=0;i<m;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){int a=ds[edge(x,i,j)],b=ds[edge(x,i,k)],c=ds[edge(x,j,k)];if(a+b+c>164||a+b<c||a+c<b||b+c<a)return false;}return true;}
Sig sigGraph(U128 x,int m){vector<int>v={0};for(int i=1;i<m;i++){int n=v.size(),a=1|(1<<i);for(int j=0;j<n;j++)v.push_back(v[j]^a);}Sig s;for(int y:v){if(!y){s.push_back(V{82});continue;}int k=__builtin_popcount(y),q=min(k,11-k),T=11-2*q;V r;if(k==2){int a=__builtin_ctz(y),b=__builtin_ctz(y&(y-1));r.push_back(82-2*ds[edge(x,a,b)]);}else for(int W=2;W<=16;W+=4){int z=(W*W-2*T*T-46)/2;if(abs(z)<=82)r.push_back(z);}s.push_back(r);}return s;}

bool triangle(int a,int b,int c){return (a+b+c)%2==0&&a<=b+c&&b<=a+c&&c<=a+b&&a+b+c<=164;}
bool acSig(Sig&s){int n=s.size();bool ch=true;while(ch){ch=false;for(int x=1;x<n;x++){V q;for(int v:s[x]){int a=(82-v)/2;bool ok=true;for(int y=1;y<n&&ok;y++)if(y!=x){int z=x^y;bool sup=false;for(int b:s[y]){for(int c:s[z])if(triangle(a,(82-b)/2,(82-c)/2)){sup=true;break;}if(sup)break;}if(!sup)ok=false;}if(ok)q.push_back(v);else ch=true;}s[x]=move(q);if(s[x].empty())return false;}}return true;}
U128 deleteV(U128 x,int m,int omit){U128 y=0;vector<int>v;for(int i=0;i<m;i++)if(i!=omit)v.push_back(i);for(int i=0;i<m-1;i++)for(int j=0;j<i;j++)y|=U128(edge(x,v[i],v[j]))<<(2*(i*(i-1)/2+j));return y;}
int main(int argc,char**argv){int mmax=atoi(argv[1]);set<U128>S={0};for(int m=2;m<=mmax;m++){set<U128>cand,next;long long tested=0,pass=0,cap=0,ref=0;auto t=chrono::steady_clock::now();for(U128 x:S){int h[10];fill(h,h+10,-1);for(int i=0;i<m-1;i++)for(int j=0;j<i;j++)if(edge(x,i,j)>=2)h[i]=j,h[j]=i;
 auto extend=[&](int high,int hc){vector<int>v(m-1,-1);if(high>=0){v[high]=hc;for(int j=0;j<m-1;j++)if(j!=high)v[j]=1-edge(x,high,j);}
 function<void(int)>rec=[&](int j){while(j<m-1&&v[j]>=0)j++;if(j==m-1){U128 y=x;for(int i=0;i<m-1;i++)y|=U128(v[i])<<(2*((m-1)*(m-2)/2+i));tested++;if(!constraints(y,m)||!psd(y,m))return;pass++;U128 z=canonical(y,m);if(cand.count(z))return;for(int i=0;i<m;i++)if(!S.count(canonical(deleteV(z,m,i),m-1)))return;cand.insert(z);return;}if(h[j]>=0){int p=h[j];if(v[p]>=0){v[j]=1-v[p];rec(j+1);v[j]=-1;}else for(int a=0;a<2;a++){v[j]=a;v[p]=1-a;rec(j+1);v[j]=v[p]=-1;}}else for(int a=0;a<2;a++){v[j]=a;rec(j+1);v[j]=-1;}};
 rec(0);};
 extend(-1,0);for(int j=0;j<m-1;j++)if(h[j]<0)for(int a=2;a<4;a++)extend(j,a);
 }
 cerr<<"m "<<m<<" generated "<<tested<<" PSD "<<pass<<" candidate graphs "<<cand.size()<<endl;
 for(U128 x:cand){if(m<=4||m>=8){next.insert(x);continue;}cache.clear();deadline=chrono::steady_clock::now()+chrono::milliseconds(500);try{Sig sig=sigGraph(x,m);if(acSig(sig)&&exists(sig))next.insert(x);else ref++;}catch(exception&e){cap++;next.insert(x);}}
 S.swap(next);cerr<<"m "<<m<<" exact refuted "<<ref<<" caps "<<cap<<" remaining "<<S.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 for(U128 x:S)cout<<m<<" "<<uint64_t(x>>64)<<" "<<uint64_t(x)<<endl;
 }}
