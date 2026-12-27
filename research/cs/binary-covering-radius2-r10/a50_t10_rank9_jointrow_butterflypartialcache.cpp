#include<bits/stdc++.h>
namespace pr{

using namespace std;constexpr int T=2;using V=vector<int16_t>;using H=vector<V>;using Sig=vector<V>;struct VH{size_t operator()(const V&v)const{size_t h=0;for(int x:v)h=h*1315423911u+x+200;return h;}};struct SH{size_t operator()(const Sig&s)const{size_t h=0;for(auto&v:s)h=h*1000003+VH{}(v);return h;}};
V masses;V opts[11][2];unordered_map<Sig,H,SH>cache;long long work=0;chrono::steady_clock::time_point deadline;
void protect(){if(++work%16384==0&&chrono::steady_clock::now()>deadline)throw runtime_error("time cap");}
H lift(const V&h,const Sig&upper,bool early){int half=h.size()/T;vector<H>L;for(auto&v:upper){H l;for(int i=0;i<(int)v.size();i+=T)l.emplace_back(v.begin()+i,v.begin()+i+T);L.push_back(move(l));}
for(int step=1;step<half;step*=2){int k=T*step;V M(2*k);for(int j=0;j<2*k;j++)for(int i=j;i<(int)h.size();i+=2*k)M[j]+=h[i];vector<H>N;for(int i=0;i<(int)L.size();i+=2){H r;for(auto&a:L[i])for(auto&b:L[i+1]){protect();V q(2*k);bool ok=true;for(int j=0;j<k;j++){int x=a[j]+b[j],y=a[j]-b[j];if(abs(x)>2*M[j]||abs(y)>2*M[j+k]||(x-2*M[j])%4||(y-2*M[j+k])%4){ok=false;break;}q[j]=x/2;q[j+k]=y/2;}if(ok){r.push_back(move(q));if(r.size()>150000)throw runtime_error("hist cap");}}if(r.empty())return {};N.push_back(move(r));}L=move(N);}
H out;for(auto&b:L[0]){V q(2*h.size());bool ok=true;for(int j=0;j<(int)h.size();j++){if(abs(b[j])>h[j]||(b[j]-h[j])%2){ok=false;break;}q[j]=(h[j]+b[j])/2;q[j+h.size()]=(h[j]-b[j])/2;}if(ok){out.push_back(move(q));if(early)return out;if(out.size()>150000)throw runtime_error("hist cap");}}return out;}
const H&solve(const Sig&s){auto i=cache.find(s);if(i!=cache.end())return i->second;H out;if(s.size()==1){out.push_back(masses);return cache.emplace(s,move(out)).first->second;}int n=s.size(),k=n/2;Sig lo(s.begin(),s.begin()+k),hi(s.begin()+k,s.end());auto&L=solve(lo);for(auto&h:L){auto q=lift(h,hi,false);for(auto&v:q){out.push_back(move(v));if(out.size()>150000)throw runtime_error("hist cap");}}return cache.emplace(s,move(out)).first->second;}
bool exists(const Sig&s){int n=s.size();if(n==1)return true;if(n<=8){int k=n/2;Sig lo(s.begin(),s.begin()+k),hi(s.begin()+k,s.end());auto&L=solve(lo);for(auto&h:L)if(!lift(h,hi,true).empty())return true;return false;}
int k=n/4,m=T*k;Sig common(s.begin(),s.begin()+k),a(s.begin()+k,s.begin()+2*k),b(s.begin()+2*k,s.begin()+3*k),c(s.begin()+3*k,s.end());
const H&L=solve(common);bool unknown=false;for(auto&t:L){try{H A=lift(t,a,false);if(A.empty())continue;H B=lift(t,b,false);if(B.empty())continue;H C=lift(t,c,false);if(C.empty())continue;if(A.size()>C.size())swap(A,C);if(B.size()>C.size())swap(B,C);
unordered_map<uint64_t,vector<const V*>> cp;for(auto&v:C){uint64_t p=0;for(int j=0;j<m;j++)p|=uint64_t(v[j]&1)<<j;cp[p].push_back(&v);}
for(auto&A0:A)for(auto&B0:B){protect();V lo(m),hi(m);uint64_t p=0;for(int j=0;j<m;j++){lo[j]=abs(t[j]-A0[j]-B0[j]);hi[j]=t[j]-abs(A0[j]-B0[j]);p|=uint64_t(lo[j]&1)<<j;}auto it=cp.find(p);if(it==cp.end())continue;for(auto*C0:it->second){bool ok=true;for(int j=0;j<m;j++)if((*C0)[j]<lo[j]||(*C0)[j]>hi[j]){ok=false;break;}if(ok)return true;}}
}catch(exception&e){unknown=true;}}
if(unknown)throw runtime_error("cap");return false;}
int rk(vector<int>v){int b[10]={},r=0;for(int x:v)while(x){int j=31-__builtin_clz(x);if(b[j])x^=b[j];else{b[j]=x;r++;break;}}return r;}
Sig sig(const vector<int>&b,int g){vector<int>v={0};for(int x:b){int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^x);}Sig s={masses};for(int i=1;i<(int)v.size();i++)s.push_back(opts[__builtin_popcount(v[i])][__builtin_parity(v[i]&g)]);return s;}


}

using namespace std;using U=uint64_t;using V=vector<int>;
int a,mu,ms,capnodes;U maskU,maskS,ru[10],rs[10],xu[1024],xs[1024];U allowed[11][2][24];long long nodes[11],choices,leaf,earlyPrunes;std::vector<std::array<int,4>>jointOpt[11][2];int massesAll[4];chrono::steady_clock::time_point deadline;bool cap=false;ofstream out;
struct G{U cols;int pat;};
vector<G> groups(U*rows,int d,int mass){map<int,U>g;for(int j=0;j<mass;j++){int p=0;for(int i=0;i<d;i++)p|=((rows[i]>>j)&1)<<i;g[p]|=1ULL<<j;}vector<G>L;for(auto [p,c]:g)L.push_back({c,p});sort(L.begin(),L.end(),[](G a,G b){return __builtin_popcountll(a.cols)>__builtin_popcountll(b.cols);});return L;}

bool orderOK(int d,U u,U s){if(!d||((d>=10-a)!=(d-1>=10-a)))return true;return make_pair(__builtin_popcountll(u),__builtin_popcountll(s))>=make_pair(__builtin_popcountll(ru[d-1]),__builtin_popcountll(rs[d-1]));}
struct Khash{size_t operator()(const string&v)const{return hash<string>{}(v);}};unordered_set<string,Khash>states[10];long long duplicates=0;
bool canonicalSeen(int d){if(d<2)return false;int n=1<<d;string h(2*n,0);for(int j=0;j<mu;j++){int p=0;for(int i=0;i<d;i++)p|=((ru[i]>>j)&1)<<i;h[p]++;}for(int j=0;j<ms;j++){int p=0;for(int i=0;i<d;i++)p|=((rs[i]>>j)&1)<<i;h[n+p]++;}
vector<V>blocks;for(int i=0;i<d;i++){if(i==0||((i>=10-a)!=(i-1>=10-a))||__builtin_popcountll(ru[i])!=__builtin_popcountll(ru[i-1])||__builtin_popcountll(rs[i])!=__builtin_popcountll(rs[i-1]))blocks.push_back({i});else blocks.back().push_back(i);}
if((int)blocks.size()==d){if(!states[d].insert(h).second){duplicates++;return true;}return false;}string best=h;V p(d);iota(p.begin(),p.end(),0);function<void(int)>rec=[&](int i){if(i==(int)blocks.size()){string s(2*n,0);for(int x=0;x<n;x++){int v=0;for(int j=0;j<d;j++)v|=((x>>p[j])&1)<<j;s[x]=h[v];s[x+n]=h[v+n];}if(s<best)best=move(s);return;}auto b=blocks[i];int start=b[0];do{for(int j=0;j<(int)b.size();j++)p[start+j]=b[j];rec(i+1);}while(next_permutation(b.begin(),b.end()));};rec(0);if(!states[d].insert(best).second){duplicates++;return true;}return false;
}
bool test(int d,U u,U s){if(!orderOK(d,u,s))return false;int n=1<<d;for(int x=0;x<n;x++){int y=x|n,k=__builtin_popcountll(y),g=__builtin_parity(y&(((1<<a)-1)<<(10-a))),w=__builtin_popcountll(xu[x]^u),z=__builtin_popcountll(xs[x]^s);if(!(allowed[k][g][z]>>w&1))return false;}for(int x=0;x<n;x++)xu[x+n]=xu[x]^u,xs[x+n]=xs[x]^s;return true;}
bool capS(int d,U s){int left=9-d;map<int,int>m;for(int j=0;j<ms;j++){int p=0;for(int i=0;i<d;i++)p|=((rs[i]>>j)&1)<<i;p|=((s>>j)&1)<<d;m[p]++;}for(auto[p,n]:m){int q=1<<(left-1); // d<=8, left>=1
 int wt=__builtin_popcountll(p);if(wt==0)q-=left;else if(wt==1)q--;if(n>q)return false;}return true;}


unordered_map<pr::Sig,bool,pr::SH>projects;long long queries=0,hits=0,hered=0,phasebad=0;
bool checkSig(const pr::Sig&sig){queries++;auto it=projects.find(sig);if(it!=projects.end()){hits++;return it->second;}pr::masses=sig[0];pr::deadline=chrono::steady_clock::now()+chrono::milliseconds(50);pr::work=0;try{bool ok=pr::exists(sig);if(projects.size()<300000)projects.emplace(sig,ok);return ok;}catch(exception&e){pr::cache.clear();return true;}}

bool project(int d){if(d<2||d>7)return true;int n=1<<d,G0=massesAll[2]-massesAll[3],gamma=((1<<a)-1)<<(10-a);pr::Sig sig={pr::V{(int16_t)massesAll[0],(int16_t)massesAll[2]}};U basis[64]={};int dim=d+d*(d-1)/2;
for(int x=1;x<n;x++){int k=__builtin_popcountll(x),g=__builtin_parity(x&gamma),rw=mu-2*__builtin_popcountll(xu[x]),sw=ms-2*__builtin_popcountll(xs[x]);pr::V q;int phase=0,base=G0+2*__builtin_popcountll(x&gamma);for(auto&v:jointOpt[k][g])if(v[1]==rw&&v[3]==sw){q.push_back(v[0]);q.push_back(v[2]);int p=v[2]-v[3]-base;assert(p%4==0);phase|=1<<((p/4)&1);}if(q.empty())return false;sig.push_back(move(q));if(phase!=3){U row=x;int t=d;for(int i=0;i<d;i++)for(int j=0;j<i;j++,t++)if((x>>i&1)&&(x>>j&1))row|=1ULL<<t;row|=U(phase==2)<<dim;while(row&((1ULL<<dim)-1)){int j=63-__builtin_clzll(row&((1ULL<<dim)-1));if(basis[j])row^=basis[j];else{basis[j]=row;row=0;break;}}if(row){phasebad++;earlyPrunes++;return false;}}}
if(d>=3){vector<pair<int,pr::Sig>>L;for(int j=0;j<d;j++){pr::Sig t;int n0=0;for(int x=0;x<n;x++)if(!(x>>j&1)){n0+=sig[x].size();t.push_back(sig[x]);}L.push_back({n0,move(t)});}sort(L.begin(),L.end(),[](auto&a,auto&b){return a.first<b.first;});for(auto&[n0,t]:L)if(!checkSig(t)){hered++;earlyPrunes++;return false;}}
bool ok=checkSig(sig);if(!ok)earlyPrunes++;return ok;}
long long partialQueries=0,partialCuts=0;
bool partialProject(int base,int step,const vector<int8_t>&v,U sr,int d){
 int m=2*step,n=1<<d,gm=((1<<a)-1)<<(10-a);
 pr::Sig t={pr::V{(int16_t)massesAll[0],(int16_t)massesAll[2]}};
 vector<int>w(v.begin(),v.end());for(int h=1;h<m;h*=2)for(int i=0;i<m;i+=2*h)for(int j=i;j<i+h;j++){int x=w[j],y=w[j+h];w[j]=x+y;w[j+h]=x-y;}
 for(int x=1;x<2*m;x++){
  int q=x<m?x:(base|(x-m)|n),k=__builtin_popcountll(q),g=__builtin_parity(q&gm);
  int rw=x<m?mu-2*__builtin_popcountll(xu[x]):w[x-m],sw=x<m?ms-2*__builtin_popcountll(xs[x]):ms-2*__builtin_popcountll(xs[q^n]^sr);
  pr::V z;for(auto&h:jointOpt[k][g])if(h[1]==rw&&h[3]==sw){z.push_back(h[0]);z.push_back(h[2]);}if(z.empty())return false;t.push_back(move(z));
 }
 partialQueries++;bool ok=checkSig(t);if(!ok)partialCuts++;return ok;
}
void search(int d){if(cap)return;if(chrono::steady_clock::now()>deadline){cap=true;return;}
 if(canonicalSeen(d))return;if(++nodes[d]>capnodes){cap=true;return;}if(!project(d))return;
 if(d==9){U u=xu[511],s=xs[511]^maskS;if(!test(d,u,s))return;int hu[1024]={},hs[1024]={};for(int j=0;j<mu;j++){int p=0;for(int i=0;i<9;i++)p|=((ru[i]>>j)&1)<<i;p|=((u>>j)&1)<<9;if(!p||++hu[p]>9-(__builtin_popcountll(p)==2))return;}for(int j=0;j<ms;j++){int p=0;for(int i=0;i<9;i++)p|=((rs[i]>>j)&1)<<i;p|=((s>>j)&1)<<9;if(__builtin_popcountll(p)==1||++hs[p]>1)return;}leaf++;for(int p=0;p<1024;p++)for(int j=0;j<hu[p];j++)out<<p<<" ";out<<"| ";for(int p=0;p<1024;p++)if(hs[p])out<<p<<" ";out<<endl;return;}
 auto gs=groups(rs,d,ms),gu=groups(ru,d,mu);int n=1<<d;V kws(n),gms(n);for(int x=0;x<n;x++){int y=x|n;kws[x]=__builtin_popcountll(y);gms[x]=__builtin_parity(y&(((1<<a)-1)<<(10-a)));}
 vector<V>lo(gu.size()+1,V(n)),hi=lo;for(int q=(int)gu.size()-1;q>=0;q--)for(int x=0;x<n;x++){int b=__builtin_popcountll(gu[q].cols);lo[q][x]=lo[q+1][x]+(__builtin_parity(x&gu[q].pat)?b:0);hi[q][x]=hi[q+1][x]+(__builtin_parity(x&gu[q].pat)?0:b);}
 unordered_map<U,bool>partialCache;long long localHit=0;function<void(int,U)>goS=[&](int q,U s){if(cap)return;if(q==(int)gs.size()){if(!capS(d,s))return;vector<U>A(n);for(int x=0;x<n;x++){int z=__builtin_popcountll(xs[x]^s);A[x]=allowed[kws[x]][gms[x]][z];if(!A[x])return;}
if(d>0&&((d>=10-a)==(d-1>=10-a))){int wu=__builtin_popcountll(ru[d-1]);if(__builtin_popcountll(s)<__builtin_popcountll(rs[d-1]))wu++;A[0]&=~((1ULL<<wu)-1);if(!A[0])return;}
V parent(n);vector<U>cols(n);for(auto G:gu){parent[G.pat]=__builtin_popcountll(G.cols);cols[G.pat]=G.cols;}
using Ls=vector<vector<int8_t>>;vector<Ls>L;for(int x=0;x<n;x++){Ls v;for(int w=0;w<=mu;w++)if(A[x]>>w&1)v.push_back({int8_t(mu-2*w)});L.push_back(move(v));}
for(int step=1;step<n;step*=2){V bound(2*step);for(int i=0;i<n;i++)bound[i%(2*step)]+=parent[i];vector<Ls>N;for(int i=0;i<(int)L.size();i+=2){Ls Q;for(auto&a:L[i])for(auto&b:L[i+1]){if(++choices%32768==0&&chrono::steady_clock::now()>deadline){cap=true;return;}vector<int8_t>v(2*step);bool ok=true;for(int j=0;j<step;j++){int x=a[j]+b[j],y=a[j]-b[j];if(abs(x)>2*bound[j]||abs(y)>2*bound[j+step]||(x-2*bound[j])%4||(y-2*bound[j+step])%4){ok=false;break;}v[j]=x/2;v[j+step]=y/2;}if(ok&&step==2){int base=i*step;U key=base;for(int j=0;j<4;j++)key=(key<<8)|uint8_t(v[j]);for(int j=0;j<4;j++)key=(key<<5)|__builtin_popcountll(xs[base+j]^s);auto it=partialCache.find(key);bool keep;if(it!=partialCache.end())keep=it->second;else{keep=partialProject(base,step,v,s,d);if(partialCache.size()<100000)partialCache.emplace(key,keep);}if(!keep)ok=false;}if(ok){Q.push_back(move(v));if(Q.size()>500000){cap=true;return;}}}if(Q.empty())return;N.push_back(move(Q));}L=move(N);}
for(auto&v:L[0]){U u=0;bool ok=true;for(int j=0;j<n;j++){if(abs(v[j])>parent[j]||(v[j]-parent[j])%2){ok=false;break;}int c=(parent[j]-v[j])/2;U m=cols[j];while(c--){U q=m&-m;m-=q;u|=q;}}if(!ok||!test(d,u,s))continue;ru[d]=u;rs[d]=s;search(d+1);if(cap)return;}
return;}U p=gs[q].cols;goS(q+1,s);while(p){U b=p&-p;p-=b;s|=b;goS(q+1,s);}};
 goS(0,0);
}
int main(int argc,char**argv){int chosen=atoi(argv[1]);int R;cin>>R;for(int root=0;root<R;root++){int gg,M[4];cin>>gg;for(int&v:M)cin>>v;mu=M[1];ms=M[3];maskU=mu<64?(1ULL<<mu)-1:0;maskS=(1ULL<<ms)-1;copy(M,M+4,massesAll);memset(allowed,0,sizeof allowed);for(int k=0;k<11;k++)for(int ga=0;ga<2;ga++){int n;cin>>n;jointOpt[k][ga].clear();for(int i=0;i<n;i++){int v[4];for(int&x:v)cin>>x;if(root==chosen){allowed[k][ga][(ms-v[3])/2]|=1ULL<<((mu-v[1])/2);jointOpt[k][ga].push_back({v[0],v[1],v[2],v[3]});}}}if(root!=chosen)continue;assert(mu<=60);allowed[0][0][0]=1;allowed[10][0][ms]=1;capnodes=100000;for(a=0;a<=0;a+=2){cap=false;memset(nodes,0,sizeof nodes);memset(xu,0,sizeof xu);memset(xs,0,sizeof xs);choices=leaf=earlyPrunes=queries=hits=hered=duplicates=phasebad=partialQueries=partialCuts=0;for(auto&v:states)v.clear();pr::cache.clear();projects.clear();deadline=chrono::steady_clock::now()+chrono::seconds(30);out.open("a50-t10-rank9-jointrow-butterflypartialcache-"+to_string(root)+"-g"+to_string(a)+".out");search(0);out.close();cout<<"root "<<root<<" a "<<a<<" nodes";for(auto x:nodes)cout<<" "<<x;cout<<" choices "<<choices<<" duplicates "<<duplicates<<" queries "<<queries<<" hits "<<hits<<" hered "<<hered<<" phasebad "<<phasebad<<" early "<<earlyPrunes<<" partialQueries "<<partialQueries<<" partialCuts "<<partialCuts<<" hist "<<leaf<<" "<<(cap?"CAP":"DONE")<<endl;}}
}
