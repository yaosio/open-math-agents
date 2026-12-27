#include<bits/stdc++.h>
using namespace std;using V=vector<int16_t>;using H=vector<V>;using Sig=vector<V>;struct Hv{size_t operator()(const V&a)const{size_t h=0;for(int x:a)h=h*1315423911u+(uint16_t)x+1;return h;}};struct Hs{size_t operator()(const Sig&s)const{size_t h=0;for(auto&v:s)h=h*1000003+Hv{}(v);return h;}};unordered_map<Sig,H,Hs>cache;long long pairtrials=0,joins=0;int M=82;vector<V>allowed(2048);map<int,int>fixedR;chrono::steady_clock::time_point deadline;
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

int can(int x){return min(x,x^2047);}
bool tri(int a,int b,int c){int t=a+b-c;return t%2==0&&t>=0&&t<=2*min(a,b)&&a+b-t/2<=82;}
bool ac(int rel){vector<int>X;for(int x=0;x<1024;x++)if(!__builtin_parity(x&rel))X.push_back(x);assert(X.size()==512);
 for(int x:X){allowed[x].clear();if(!x){allowed[x]={82};continue;}int k=__builtin_popcount(x);k=min(k,11-k);int T=11-2*k;for(int w=2;w<=16;w+=4){int r=(w*w-2*T*T-46)/2;if(abs(r)<=82&&(!fixedR.count(x)||fixedR[x]==r))allowed[x].push_back(r);}if(allowed[x].empty())return false;}
 bool ch=true;while(ch){ch=false;for(int x:X)if(x){V q;auto&old=allowed[x];for(int v:old){int a=(82-v)/2;bool ok=true;for(int y:X)if(y&&y!=x){int z=can(x^y);bool sup=false;for(int yy:allowed[y]){for(int zz:allowed[z])if(tri(a,(82-yy)/2,(82-zz)/2)){sup=true;break;}if(sup)break;}if(!sup){ok=false;break;}}if(ok)q.push_back(v);else ch=true;}old=move(q);if(old.empty())return false;}}
 return true;}
Sig signature(vector<int>bs,int g){vector<int>v={0};for(int x:bs){int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^x);}Sig s;for(int x:v)s.push_back(allowed[can(x)]);return s;}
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

int main(int argc,char**argv){int w=atoi(argv[1]),dmax=atoi(argv[2]);int z=11-w,rel=((1<<w)-1)<<z;vector<int>ed;for(int j=0;j<z;j++)ed.push_back(1<<j);for(int j=z+1;j<11;j++)ed.push_back((1<<z)|(1<<j));
 int total=0,acbad=0,badcount=0,live=0;for(int h=0;h<=z;h++)for(int n76=0;n76<=1;n76++)for(int n68=0;n68<=min(5,w-1-n76);n68++){if(n76&&n68)continue;for(int n52=0;n52<=w-1-n76-n68;n52++){
 int n28=w-1-n76-n68-n52;total++;fixedR.clear();for(int i=0;i<z;i++)fixedR[1<<i]=(i<h?-54:-6);
 int j=z+1;for(auto [n,d]:vector<pair<int,int>>{{n76,76},{n68,68},{n52,52},{n28,28}})for(int k=0;k<n;k++,j++)fixedR[can((1<<z)|(1<<j))]=82-2*d;
 if(!ac(rel)){acbad++;cout<<"ACBAD "<<w<<" "<<h<<" "<<n76<<" "<<n68<<" "<<n52<<" "<<n28<<endl;continue;}
 if(!dmax){live++;cout<<"LIVE "<<w<<" "<<h<<" "<<n76<<" "<<n68<<" "<<n52<<" "<<n28<<endl;continue;}
 cache.clear();unordered_set<Sig,Hs>seen;bool bad=false;int tries=0,caps=0;for(int d=4;d<=dmax&&!bad;d++)for(int mask=1;mask<(1<<(int)ed.size());mask++)if(__builtin_popcount(mask)==d){vector<int>bs;for(int i=0;i<(int)ed.size();i++)if(mask>>i&1)bs.push_back(ed[i]);auto v=bs;v.push_back(2047);if(rankGF2(v)!=d+1)continue;Sig sig=signature(bs,0);if(!seen.insert(sig).second)continue;tries++;deadline=chrono::steady_clock::now()+chrono::seconds(2);try{if(!exists(sig)){bad=true;badcount++;cout<<"BAD "<<w<<" "<<h<<" "<<n76<<" "<<n68<<" "<<n52<<" "<<n28<<" "<<d;for(int x:bs)cout<<" "<<x;cout<<endl;break;}}catch(exception&e){caps++;cache.clear();}}
 if(!bad){live++;cout<<"LIVE "<<w<<" "<<h<<" "<<n76<<" "<<n68<<" "<<n52<<" "<<n28<<" "<<caps<<endl;}
 cerr<<"class "<<w<<" "<<h<<" "<<n76<<" "<<n68<<" "<<n52<<" "<<n28<<" "<<(bad?"bad":"live")<<" tries "<<tries<<" caps "<<caps<<endl;
 }}cerr<<"total "<<total<<" acbad "<<acbad<<" bad "<<badcount<<" live "<<live<<endl;}
