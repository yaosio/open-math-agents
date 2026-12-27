#include<bits/stdc++.h>
using namespace std;constexpr int T=8;using V=vector<int16_t>;using H=vector<V>;using Sig=vector<V>;struct VH{size_t operator()(const V&v)const{size_t h=0;for(int x:v)h=h*1315423911u+x+200;return h;}};struct SH{size_t operator()(const Sig&s)const{size_t h=0;for(auto&v:s)h=h*1000003+VH{}(v);return h;}};
V masses;V opts[11][2];unordered_map<Sig,H,SH>cache;long long work=0;chrono::steady_clock::time_point deadline;
void protect(){if(++work%16384==0&&chrono::steady_clock::now()>deadline)throw runtime_error("time cap");}
H lift(const V&h,const Sig&upper,bool early){int half=h.size()/T;vector<H>L;for(auto&v:upper){H l;for(int i=0;i<(int)v.size();i+=T)l.emplace_back(v.begin()+i,v.begin()+i+T);L.push_back(move(l));}
for(int step=1;step<half;step*=2){int k=T*step;V M(2*k);for(int j=0;j<2*k;j++)for(int i=j;i<(int)h.size();i+=2*k)M[j]+=h[i];vector<H>N;for(int i=0;i<(int)L.size();i+=2){H r;for(auto&a:L[i])for(auto&b:L[i+1]){protect();V q(2*k);bool ok=true;for(int j=0;j<k;j++){int x=a[j]+b[j],y=a[j]-b[j];if(abs(x)>2*M[j]||abs(y)>2*M[j+k]||(x-2*M[j])%4||(y-2*M[j+k])%4){ok=false;break;}q[j]=x/2;q[j+k]=y/2;}if(ok){r.push_back(move(q));if(r.size()>150000)throw runtime_error("hist cap");}}if(r.empty())return {};N.push_back(move(r));}L=move(N);}
H out;for(auto&b:L[0]){V q(2*h.size());bool ok=true;for(int j=0;j<(int)h.size();j++){if(abs(b[j])>h[j]||(b[j]-h[j])%2){ok=false;break;}q[j]=(h[j]+b[j])/2;q[j+h.size()]=(h[j]-b[j])/2;}if(ok){out.push_back(move(q));if(early)return out;if(out.size()>150000)throw runtime_error("hist cap");}}return out;}
const H&solve(const Sig&s){auto i=cache.find(s);if(i!=cache.end())return i->second;H out;if(s.size()==1){out.push_back(masses);return cache.emplace(s,move(out)).first->second;}int n=s.size(),k=n/2;Sig lo(s.begin(),s.begin()+k),hi(s.begin()+k,s.end());auto&L=solve(lo);for(auto&h:L){auto q=lift(h,hi,false);for(auto&v:q){out.push_back(move(v));if(out.size()>150000)throw runtime_error("hist cap");}}return cache.emplace(s,move(out)).first->second;}
bool exists(const Sig&s){int n=s.size();if(n==1)return true;if(n<=4){int k=n/2;Sig lo(s.begin(),s.begin()+k),hi(s.begin()+k,s.end());auto&L=solve(lo);for(auto&h:L)if(!lift(h,hi,true).empty())return true;return false;}
int k=n/4,m=T*k;Sig common(s.begin(),s.begin()+k),a(s.begin()+k,s.begin()+2*k),b(s.begin()+2*k,s.begin()+3*k),c(s.begin()+3*k,s.end());
const H&L=solve(common);bool unknown=false;for(auto&t:L){try{H A=lift(t,a,false);if(A.empty())continue;H B=lift(t,b,false);if(B.empty())continue;H C=lift(t,c,false);if(C.empty())continue;if(A.size()>C.size())swap(A,C);if(B.size()>C.size())swap(B,C);
unordered_map<uint64_t,vector<const V*>> cp;for(auto&v:C){uint64_t p=0;for(int j=0;j<m;j++)p|=uint64_t(v[j]&1)<<j;cp[p].push_back(&v);}
for(auto&A0:A)for(auto&B0:B){protect();V lo(m),hi(m);uint64_t p=0;for(int j=0;j<m;j++){lo[j]=abs(t[j]-A0[j]-B0[j]);hi[j]=t[j]-abs(A0[j]-B0[j]);p|=uint64_t(lo[j]&1)<<j;}auto it=cp.find(p);if(it==cp.end())continue;for(auto*C0:it->second){bool ok=true;for(int j=0;j<m;j++)if((*C0)[j]<lo[j]||(*C0)[j]>hi[j]){ok=false;break;}if(ok)return true;}}
}catch(exception&e){unknown=true;}}
if(unknown)throw runtime_error("cap");return false;}
int rk(vector<int>v){int b[10]={},r=0;for(int x:v)while(x){int j=31-__builtin_clz(x);if(b[j])x^=b[j];else{b[j]=x;r++;break;}}return r;}
Sig sig(const vector<int>&b,int g){vector<int>v={0};for(int x:b){int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^x);}Sig s={masses};for(int i=1;i<(int)v.size();i++)s.push_back(opts[__builtin_popcount(v[i])][__builtin_parity(v[i]&g)]);return s;}



V D[512];Sig sig2(vector<int>b){vector<int>v={0};for(int x:b){int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^x);}Sig s={masses};for(int i=1;i<(int)v.size();i++)s.push_back(D[v[i]]);return s;}
int main(int argc,char**argv){int dmax=atoi(argv[1]),limit=atoi(argv[2]),R;set<array<int,4>>live0;{ifstream in("a50-t10-rank8-twosided-max-forest3-three.out");string l;while(getline(in,l)){istringstream v(l);string t;array<int,4>a;v>>t;for(int&x:a)v>>x;if(t=="LIVE")live0.insert(a);}}cin>>R;
for(int root=0;root<R;root++){int rg;cin>>rg;masses.resize(T);for(auto&x:masses)cin>>x;for(int k=0;k<=10;k++)for(int ga=0;ga<2;ga++){int n;cin>>n;opts[k][ga].resize(n*T);for(auto&x:opts[k][ga])cin>>x;}if(root!=1)continue;int j=masses[2]<=masses[3]?2:3,K=masses[j];assert(K==4);
for(int w:{4,6,8,10}){if(!live0.count({root,w,0,0}))continue;int z=10-w,rel=((1<<w)-1)<<z;vector<int>X={0},bs;for(int x=1;x<512;x++)if(!__builtin_parity(x&rel)&&find(X.begin(),X.end(),x)==X.end()){bs.push_back(x);int n=X.size();for(int i=0;i<n;i++)X.push_back(X[i]^x);}assert(X.size()==256);
V A[512];int mask[256]={};for(int i=1;i<256;i++){int x=X[i];A[x]=opts[__builtin_popcount(x)][0];for(int p=0;p<(int)A[x].size();p+=T)mask[i]|=1<<((A[x][p+j]+K)/2);}
ifstream f("a50-t10-rank8-W12-smallS"+to_string(root)+"-"+to_string(w)+".out");vector<int>P(K);int mult,idx=0,total=0,eligible=0,bad=0,capsum=0;while(f>>P[0]){for(int i=1;i<K;i++)f>>P[i];idx++;total++;bool feasible=true;for(int i=1;i<256;i++){int c=0;for(int p:P)c+=__builtin_parity(p&i);if(!(mask[i]>>(K-c)&1)){feasible=false;break;}}if(!feasible)continue;eligible++;
for(int i=1;i<256;i++){int x=X[i],val=K;for(int p:P)val-=2*__builtin_parity(p&i);D[x].clear();for(int k=0;k<(int)A[x].size();k+=T)if(A[x][k+j]==val)D[x].insert(D[x].end(),A[x].begin()+k,A[x].begin()+k+T);assert(!D[x].empty());}
vector<int>E(X.begin()+1,X.end());sort(E.begin(),E.end(),[](int a,int b){return make_pair(D[a].size(),a)<make_pair(D[b].size(),b);});E.resize(limit);
bool fail=false;int caps=0,tries=0;cache.clear();unordered_set<Sig,SH>seen;for(int d=2;d<=dmax&&!fail;d++){vector<int>b;function<void(int)>rec=[&](int q){if(fail)return;if((int)b.size()==d){auto v=b;v.push_back(1023);if(rk(v)!=d+1)return;auto s=sig2(b);if(!seen.insert(s).second)return;tries++;deadline=chrono::steady_clock::now()+chrono::milliseconds(150);work=0;try{if(!exists(s)){fail=true;bad++;cout<<"BAD "<<root<<" "<<w<<" "<<idx-1<<" "<<d;for(int x:b)cout<<" "<<x;cout<<endl;}}catch(exception&e){caps++;cache.clear();}return;}for(int i=q;i<(int)E.size();i++){b.push_back(E[i]);rec(i+1);b.pop_back();if(fail)return;}};rec(0);}capsum+=caps;if(!fail)cout<<"LIVE "<<root<<" "<<w<<" "<<idx-1<<" "<<caps<<" "<<tries<<endl;
}
cerr<<"root "<<root<<" w "<<w<<" K "<<K<<" total "<<total<<" eligible "<<eligible<<" bad "<<bad<<" caps "<<capsum<<endl;}}
}
