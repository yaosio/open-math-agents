#include<bits/stdc++.h>
using namespace std;using V=vector<int16_t>;using H=vector<V>;using Sig=vector<V>;struct Hv{size_t operator()(const V&a)const{size_t h=0;for(int x:a)h=h*1315423911u+(uint16_t)x+1;return h;}};struct Hs{size_t operator()(const Sig&s)const{size_t h=0;for(auto&v:s)h=h*1000003+Hv{}(v);return h;}};unordered_map<Sig,H,Hs>cache;long long pairtrials=0,joins=0;int M=82;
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
 for(auto&[t,aa0]:aa){auto ib=bb.find(t),ic=cc.find(t);if(ib==bb.end()||ic==cc.end())continue;auto&bb0=ib->second;auto&cc0=ic->second;
  unordered_map<uint64_t,vector<const V*>>cp;for(auto*c0:cc0){uint64_t z=0;for(int j=0;j<k;j++)z|=uint64_t((*c0)[j]&1)<<j;cp[z].push_back(c0);}
  for(auto*a0:aa0)for(auto*b0:bb0){pairtrials++;V lo(k),hi(k);uint64_t par=0;for(int j=0;j<k;j++){lo[j]=abs(t[j]-(*a0)[j]-(*b0)[j]);hi[j]=t[j]-abs((*a0)[j]-(*b0)[j]);par|=uint64_t(lo[j]&1)<<j;}
   auto it=cp.find(par);if(it==cp.end())continue;for(auto*c0:it->second){joins++;bool ok=true;for(int j=0;j<k;j++)if((*c0)[j]<lo[j]||(*c0)[j]>hi[j]){ok=false;break;}if(!ok)continue;V q(n);for(int j=0;j<k;j++){int f=((*a0)[j]+(*b0)[j]+(*c0)[j]-t[j])/2;q[j]=f;q[j+k]=(*b0)[j]-f;q[j+2*k]=(*a0)[j]-f;q[j+3*k]=t[j]-(*a0)[j]-(*b0)[j]+f;}out.push_back(move(q));if(out.size()>500000)throw runtime_error("hist cap");}
  }
 }
 }
 sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return cache.emplace(s,move(out)).first->second;
}
Sig signature(vector<int>b,int gamma){vector<int>v={0};for(int x:b){int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^x);}Sig s;for(int i=0;i<(int)v.size();i++){if(!i){s.push_back(V{82});continue;}int w=v[i],k=__builtin_popcount(w);k=min(k,11-k);int x=11-2*k,g=__builtin_parity(w&gamma);V r;for(int W=0;W<=16;W+=2)if(W%4==(g?0:2)){int z=(W*W-2*x*x-46)/2;if(abs(z)<=82)r.push_back(z);}s.push_back(r);}return s;}


H liftGiven(const V&h,const Sig&upper){int half=h.size();vector<H>layers;for(auto&choices:upper){H v;for(int x:choices)v.push_back(V{(int16_t)x});layers.push_back(move(v));}int step=1;
 while(step<half){V bound(2*step);for(int j=0;j<2*step;j++)for(int i=j;i<half;i+=2*step)bound[j]+=h[i];vector<H>newl;for(int i=0;i<(int)layers.size();i+=2){H r;for(auto&a:layers[i])for(auto&b:layers[i+1]){V q(2*step);bool ok=true;for(int j=0;j<step;j++){int x=a[j]+b[j],y=a[j]-b[j];if(abs(x)>2*bound[j]||abs(y)>2*bound[j+step]||(x-2*bound[j])%4||(y-2*bound[j+step])%4){ok=false;break;}q[j]=x/2;q[j+step]=y/2;}if(ok){r.push_back(move(q));if(r.size()>200000)throw runtime_error("lift cap");}}if(r.empty())return {};newl.push_back(move(r));}layers=move(newl);step*=2;}
 H out;for(auto&b:layers[0]){V q(half);bool ok=true;for(int j=0;j<half;j++){if(abs(b[j])>h[j]||(b[j]-h[j])%2){ok=false;break;}q[j]=(h[j]+b[j])/2;}if(ok)out.push_back(move(q));}return out;
}
bool exists(const Sig&s){int n=s.size();if(n<=16)return !solve(s).empty();int k=n/4;Sig common(s.begin(),s.begin()+k),a(s.begin()+k,s.begin()+2*k),b(s.begin()+2*k,s.begin()+3*k),c(s.begin()+3*k,s.end());const H&T=solve(common);if(T.empty())return false;
 bool unknown=false;long long tried=0;
 for(const V&t:T){tried++;try{
  H A=liftGiven(t,a);if(A.empty())continue;H B=liftGiven(t,b);if(B.empty())continue;H C=liftGiven(t,c);if(C.empty())continue;
  if(A.size()*B.size()>A.size()*C.size())swap(B,C);if(A.size()>B.size())swap(A,B);
  unordered_map<uint64_t,vector<const V*>>cp;for(auto&c0:C){uint64_t z=0;for(int j=0;j<k;j++)z|=uint64_t(c0[j]&1)<<j;cp[z].push_back(&c0);}
  for(auto&a0:A)for(auto&b0:B){V lo(k),hi(k);uint64_t par=0;for(int j=0;j<k;j++){lo[j]=abs(t[j]-a0[j]-b0[j]);hi[j]=t[j]-abs(a0[j]-b0[j]);par|=uint64_t(lo[j]&1)<<j;}
   auto it=cp.find(par);if(it==cp.end())continue;for(auto*c0:it->second){bool ok=true;for(int j=0;j<k;j++)if((*c0)[j]<lo[j]||(*c0)[j]>hi[j]){ok=false;break;}if(ok)return true;}
  }
 }catch(exception&e){unknown=true;}
 if(tried>200000)throw runtime_error("common cap");
 }if(unknown)throw runtime_error("lift cap");return false;}
int rankGF2(vector<int>v){int b[11]={},r=0;for(int x:v)while(x){int j=31-__builtin_clz(x);if(b[j])x^=b[j];else{b[j]=x;r++;break;}}return r;}
int main(int argc,char**argv){int dmax=atoi(argv[1]);int capcount=0,excluded=0,live=0;for(int w:{4,6,8,10}){int z=11-w;vector<int>ed;for(int i=0;i<z;i++)ed.push_back(1<<i);for(int i=z+1;i<11;i++)ed.push_back((1<<z)|(1<<i));
 for(int a=0;a<=z;a++)for(int b=0;b<=w/2;b++){if(a||b)continue;cache.clear();int gamma=((1<<a)-1)|(((1<<b)-1)<<z);bool bad=false;int caps=0,tries=0;unordered_set<Sig,Hs>seen;auto t=chrono::steady_clock::now();
  for(int d=3;d<=dmax&&!bad;d++)for(int mask=1;mask<(1<<(int)ed.size());mask++)if(__builtin_popcount(mask)==d){vector<int>bs;for(int i=0;i<(int)ed.size();i++)if(mask>>i&1)bs.push_back(ed[i]);auto tmp=bs;tmp.push_back(2047);if(rankGF2(tmp)!=d+1)continue;Sig sig=signature(bs,gamma);if(!seen.insert(sig).second)continue;tries++;
  try{if(!exists(sig)){bad=true;excluded++;cout<<"BAD "<<z<<" "<<w<<" "<<a<<" "<<b<<" "<<d;for(int v:bs)cout<<" "<<v;cout<<endl;break;}}catch(exception&e){caps++;cache.clear();}}
  if(!bad){live++;cout<<"LIVE "<<z<<" "<<w<<" "<<a<<" "<<b<<" "<<caps<<endl;}capcount+=caps;
  cerr<<"class "<<z<<" "<<w<<" "<<a<<" "<<b<<" "<<(bad?"bad":"live")<<" tries "<<tries<<" caps "<<caps<<" time "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }}
 cerr<<"total excluded "<<excluded<<" live "<<live<<" caps "<<capcount<<endl;
}
