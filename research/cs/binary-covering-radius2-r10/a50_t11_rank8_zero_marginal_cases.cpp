#include<bits/stdc++.h>
using namespace std;using V=vector<int16_t>;using H=vector<V>;using Sig=vector<V>;struct Hv{size_t operator()(const V&a)const{size_t h=0;for(int x:a)h=h*1315423911u+(uint16_t)x+1;return h;}};struct Hs{size_t operator()(const Sig&s)const{size_t h=0;for(auto&v:s)h=h*1000003+Hv{}(v);return h;}};unordered_map<Sig,H,Hs>cache;int SM,LG,HG;map<int,int>fixedR0;set<int>fixedR1;vector<V>allowed(2048);map<int,pair<int,int>>fixedBoth;chrono::steady_clock::time_point deadline;long long capcells=0;
void push(H&r,V&&q){r.push_back(move(q));if(r.size()>400000)throw runtime_error("hist cap");}
H liftGiven(const V&h,const Sig&upper){int half=h.size()/2;vector<H>layers;for(auto&choices:upper){H v;for(int i=0;i<(int)choices.size();i+=2)v.push_back(V{choices[i],choices[i+1]});layers.push_back(move(v));}int step=1;
 while(step<half){int k=2*step;V bound(2*k);for(int j=0;j<2*k;j++)for(int i=j;i<2*half;i+=2*k)bound[j]+=h[i];vector<H>newl;for(int i=0;i<(int)layers.size();i+=2){if(chrono::steady_clock::now()>deadline)throw runtime_error("time cap");H r;for(auto&a:layers[i])for(auto&b:layers[i+1]){V q(2*k);bool ok=true;for(int j=0;j<k;j++){int x=a[j]+b[j],y=a[j]-b[j];if(abs(x)>2*bound[j]||abs(y)>2*bound[j+k]||(x-2*bound[j])%4||(y-2*bound[j+k])%4){ok=false;break;}q[j]=x/2;q[j+k]=y/2;}if(ok)push(r,move(q));}if(r.empty())return {};newl.push_back(move(r));}layers=move(newl);step*=2;}
 H out;if(layers.empty())return out;for(auto&b:layers[0]){V q(4*half);bool ok=true;for(int j=0;j<2*half;j++){if(abs(b[j])>h[j]||(b[j]-h[j])%2){ok=false;break;}q[j]=(h[j]+b[j])/2;q[j+2*half]=(h[j]-b[j])/2;}if(ok)push(out,move(q));}return out;}
const H&solve(const Sig&s){auto it=cache.find(s);if(it!=cache.end())return it->second;if(capcells>25000000)throw runtime_error("cache cap");int n=s.size();H out;if(n==1){out.push_back(V{(int16_t)SM,(int16_t)LG});return cache.emplace(s,move(out)).first->second;}
 if(n<=8){int half=n/2;Sig lo(s.begin(),s.begin()+half),hi(s.begin()+half,s.end());const H&older=solve(lo);for(auto&h:older){auto q=liftGiven(h,hi);for(auto&v:q)push(out,move(v));}}
 else{int k=n/4,m=2*k;Sig a(s.begin(),s.begin()+2*k),b(s.begin(),s.begin()+k),c=b;b.insert(b.end(),s.begin()+2*k,s.begin()+3*k);c.insert(c.end(),s.begin()+3*k,s.end());
 const H&A=solve(a);if(A.empty())return cache.emplace(s,move(out)).first->second;const H&B=solve(b);if(B.empty())return cache.emplace(s,move(out)).first->second;const H&C=solve(c);if(C.empty())return cache.emplace(s,move(out)).first->second;
 using G=unordered_map<V,vector<const V*>,Hv>;auto group=[&](const H&L){G g;for(auto&v:L){V t(m);for(int i=0;i<m;i++)t[i]=v[i]+v[i+m];g[t].push_back(&v);}return g;};G aa=group(A),bb=group(B),cc=group(C);
 for(auto&[t,aa0]:aa){if(chrono::steady_clock::now()>deadline)throw runtime_error("time cap");auto ib=bb.find(t),ic=cc.find(t);if(ib==bb.end()||ic==cc.end())continue;auto&bb0=ib->second;auto&cc0=ic->second;unordered_map<uint64_t,vector<const V*>>cp;for(auto*c0:cc0){uint64_t z=0;for(int j=0;j<m;j++)z|=uint64_t((*c0)[j]&1)<<j;cp[z].push_back(c0);}
  for(auto*a0:aa0)for(auto*b0:bb0){V lo(m),hi(m);uint64_t par=0;for(int j=0;j<m;j++){lo[j]=abs(t[j]-(*a0)[j]-(*b0)[j]);hi[j]=t[j]-abs((*a0)[j]-(*b0)[j]);par|=uint64_t(lo[j]&1)<<j;}
   auto it=cp.find(par);if(it==cp.end())continue;for(auto*c0:it->second){bool ok=true;for(int j=0;j<m;j++)if((*c0)[j]<lo[j]||(*c0)[j]>hi[j]){ok=false;break;}if(!ok)continue;V q(2*n);for(int j=0;j<m;j++){int f=((*a0)[j]+(*b0)[j]+(*c0)[j]-t[j])/2;q[j]=f;q[j+m]=(*b0)[j]-f;q[j+2*m]=(*a0)[j]-f;q[j+3*m]=t[j]-(*a0)[j]-(*b0)[j]+f;}push(out,move(q));}}
 }}
 sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());capcells+=out.size()*2*n;return cache.emplace(s,move(out)).first->second;
}
bool exists(const Sig&s){int n=s.size();if(n<=8)return !solve(s).empty();int k=n/4,m=2*k;Sig common(s.begin(),s.begin()+k),a(s.begin()+k,s.begin()+2*k),b(s.begin()+2*k,s.begin()+3*k),c(s.begin()+3*k,s.end());const H&T=solve(common);if(T.empty())return false;bool unknown=false;for(auto&t:T){if(chrono::steady_clock::now()>deadline)throw runtime_error("time cap");try{H A=liftGiven(t,a);if(A.empty())continue;H B=liftGiven(t,b);if(B.empty())continue;H C=liftGiven(t,c);if(C.empty())continue;if(A.size()>C.size())swap(A,C);if(B.size()>C.size())swap(B,C);
 unordered_map<uint64_t,vector<const V*>>cp;for(auto&c0:C){uint64_t z=0;for(int j=0;j<m;j++)z|=uint64_t(c0[j]&1)<<j;cp[z].push_back(&c0);}
 for(auto&a0:A)for(auto&b0:B){V lo(m),hi(m);uint64_t par=0;for(int j=0;j<m;j++){lo[j]=abs(t[j]-a0[j]-b0[j]);hi[j]=t[j]-abs(a0[j]-b0[j]);par|=uint64_t(lo[j]&1)<<j;}auto it=cp.find(par);if(it==cp.end())continue;for(auto*c0:it->second){bool ok=true;for(int j=0;j<m;j++)if((*c0)[j]<lo[j]||(*c0)[j]>hi[j]){ok=false;break;}if(ok)return true;}}
 }catch(exception&e){unknown=true;}}if(unknown)throw runtime_error("lift cap");return false;}
V options(int k,int g){V a;int x=11-2*k;for(int w=0;w<=16;w+=2)if(w%4==(g?0:2)){int r=(w*w-2*x*x-46)/2;if(abs(r)<=82)a.push_back(r);}return a;}
bool triangle(int a,int b,int c,int n){return (a+b+c)%2==0&&a<=b+c&&b<=a+c&&c<=a+b&&a+b+c<=2*n;}
bool ac(int a,int b){int U=(1<<a)-1,VV=((1<<b)-1)<<a;vector<int>X;for(int x=0;x<(1<<(a+b));x++)if(!__builtin_parity(x&U)&&!__builtin_parity(x&VV))X.push_back(x);assert(X.size()==256);
 for(int x:X){allowed[x].clear();if(x==0){allowed[x]={18,64};continue;}int w=__builtin_popcount(x);w=min(w,11-w);for(int r:options(w,0))for(int s:options(w,0)){if((r+s-36)%4||(r-s-128)%4||abs(r+s)>36||abs(r-s)>128)continue;int x0=(r+s)/2,x1=(r-s)/2;if(fixedR0.count(x)&&fixedR0[x]!=x0)continue;if(fixedR1.count(x)&&x1<0)continue;if(fixedBoth.count(x)&&fixedBoth[x]!=make_pair(x0,x1))continue;allowed[x].push_back(x0);allowed[x].push_back(x1);}if(allowed[x].empty())return false;}
 bool change=true;int del=0;while(change){change=false;
 for(int x:X)if(x){V q;auto &old=allowed[x];for(int i=0;i<(int)old.size();i+=2){int ax=(18-old[i])/2,bx=(64-old[i+1])/2;bool ok=true;
  for(int y:X)if(y&&y!=x){int z=x^y;bool support=false;auto &Y=allowed[y];auto&Z=allowed[z];
   for(int j=0;j<(int)Y.size()&&!support;j+=2){int ay=(18-Y[j])/2,by=(64-Y[j+1])/2;for(int k=0;k<(int)Z.size();k+=2)if(triangle(ax,ay,(18-Z[k])/2,18)&&triangle(bx,by,(64-Z[k+1])/2,64)){support=true;break;}}
   if(!support){ok=false;break;}
  }
  if(ok)q.push_back(old[i]),q.push_back(old[i+1]);else{change=true;del++;}
 }
 old=move(q);if(old.empty())return false;
 }}
 cerr<<" AC deleted "<<del<<" ";return true;}
Sig signature(vector<int>bs,int g){vector<int>v={0};for(int x:bs){int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^x);}Sig s;for(int x:v)s.push_back(allowed[x]);return s;}
int rankGF2(vector<int>v){int b[11]={},r=0;for(int x:v)while(x){int j=31-__builtin_clz(x);if(b[j])x^=b[j];else{b[j]=x;r++;break;}}return r;}


int main(int argc,char**argv){SM=18;LG=64;HG=0;int dmax=atoi(argv[1]);int a=5,b=5;vector<int>ed={3,5,9,17,96,160,288,544};
 fixedR0.clear();fixedR1.clear();for(int of:{0,5})for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){int x=(1<<(of+i))|(1<<(of+j));fixedR0[x]=2;fixedR1.insert(x);}
 vector<int>X={0};for(int v:{3,5,9,17}){int n=X.size();for(int i=0;i<n;i++)X.push_back(X[i]^v);}vector<int>ids;for(int x:X)if(__builtin_popcount(x)==4)ids.push_back(x);assert(ids.size()==5);
 int n;cin>>n;vector<vector<pair<int,int>>>P(n,vector<pair<int,int>>(5));for(auto&v:P)for(auto&[x,y]:v)cin>>x>>y;
 for(int i=0;i<n;i++)for(int j=i;j<n;j++){fixedBoth.clear();for(int k=0;k<5;k++){fixedBoth[ids[k]]=P[i][k];fixedBoth[ids[k]<<5]=P[j][k];}
 cache.clear();capcells=0;if(!ac(a,b)){cout<<"ACBAD "<<i<<" "<<j<<endl;continue;}int caps=0,tries=0;bool bad=false;unordered_set<Sig,Hs>seen;auto t=chrono::steady_clock::now();
 for(int d=4;d<=dmax&&!bad;d++)for(int mask=1;mask<256;mask++)if(__builtin_popcount(mask)==d){vector<int>bs;for(int k=0;k<8;k++)if(mask>>k&1)bs.push_back(ed[k]);Sig sig=signature(bs,0);if(!seen.insert(sig).second)continue;tries++;deadline=chrono::steady_clock::now()+chrono::seconds(2);
 try{if(!exists(sig)){bad=true;cout<<"BAD "<<i<<" "<<j<<" "<<d;for(int x:bs)cout<<" "<<x;cout<<endl;break;}}catch(exception&e){caps++;cache.clear();capcells=0;}}
 if(!bad)cout<<"LIVE "<<i<<" "<<j<<" "<<caps<<endl;cerr<<i<<" "<<j<<" "<<(bad?"bad":"live")<<" tries "<<tries<<" caps "<<caps<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }}
