#include<bits/stdc++.h>
using namespace std;using V=vector<int16_t>;using H=vector<V>;using Sig=vector<V>;struct Hv{size_t operator()(const V&a)const{size_t h=0;for(int x:a)h=h*1315423911u+(uint16_t)x+1;return h;}};struct Hs{size_t operator()(const Sig&s)const{size_t h=0;for(auto&v:s)h=h*1000003+Hv{}(v);return h;}};unordered_map<Sig,H,Hs>cache;long long pairtrials=0,joins=0;int M=82;vector<V>allowed(2048);map<int,int>fixedR;
const H&solve(const Sig&s){auto it=cache.find(s);if(it!=cache.end())return it->second;int n=s.size();H out;if(n==1){out.push_back(V{(int16_t)M});return cache.emplace(s,move(out)).first->second;}
 if(n<=16){int half=n/2;Sig lo(s.begin(),s.begin()+half);const H&older=solve(lo);for(auto&h:older){
  vector<H>layers;for(int i=half;i<n;i++){H v;for(int x:s[i])v.push_back(V{(int16_t)x});layers.push_back(move(v));}
  int step=1;while(step<half){V bound(2*step);for(int j=0;j<2*step;j++)for(int i=j;i<half;i+=2*step)bound[j]+=h[i];vector<H>newl;
   for(int i=0;i<(int)layers.size();i+=2){H r;for(auto&a:layers[i])for(auto&b:layers[i+1]){V q(2*step);bool ok=true;for(int j=0;j<step;j++){int x=a[j]+b[j],y=a[j]-b[j];if(abs(x)>2*bound[j]||abs(y)>2*bound[j+step]||(x-2*bound[j])%4||(y-2*bound[j+step])%4){ok=false;break;}q[j]=x/2;q[j+step]=y/2;}if(ok)r.push_back(move(q));}newl.push_back(move(r));}
   layers=move(newl);step*=2;if(any_of(layers.begin(),layers.end(),[](const H&v){return v.empty();}))break;
  }
  if(step==half)for(auto&b:layers[0]){V q(n);bool ok=true;for(int j=0;j<half;j++){if(abs(b[j])>h[j]||(b[j]-h[j])%2){ok=false;break;}q[j]=(h[j]+b[j])/2;q[j+half]=(h[j]-b[j])/2;}if(ok)out.push_back(move(q));}
 }}else{int k=n/4;Sig a(s.begin(),s.begin()+2*k),b(s.begin(),s.begin()+k),c=b;b.insert(b.end(),s.begin()+2*k,s.begin()+3*k);c.insert(c.end(),s.begin()+3*k,s.end());
 const H&A=solve(a);if(A.empty())return cache.emplace(s,move(out)).first->second;const H&B=solve(b);if(B.empty())return cache.emplace(s,move(out)).first->second;const H&C=solve(c);if(C.empty())return cache.emplace(s,move(out)).first->second;
 using G=unordered_map<V,vector<const V*>,Hv>;auto group=[&](const H&L){G g;for(auto&v:L){V t(k);for(int i=0;i<k;i++)t[i]=v[i]+v[i+k];g[t].push_back(&v);}return g;};G aa=group(A),bb=group(B),cc=group(C);
 for(auto&[t,aa0]:aa){auto ib=bb.find(t),ic=cc.find(t);if(ib==bb.end()||ic==cc.end())continue;auto&bb0=ib->second;auto&cc0=ic->second;
  unordered_map<uint64_t,vector<const V*>>cp;for(auto*c0:cc0){uint64_t z=0;for(int j=0;j<k;j++)z|=uint64_t((*c0)[j]&1)<<j;cp[z].push_back(c0);}
  for(auto*a0:aa0)for(auto*b0:bb0){pairtrials++;V lo(k),hi(k);uint64_t par=0;for(int j=0;j<k;j++){lo[j]=abs(t[j]-(*a0)[j]-(*b0)[j]);hi[j]=t[j]-abs((*a0)[j]-(*b0)[j]);par|=uint64_t(lo[j]&1)<<j;}
   auto it=cp.find(par);if(it==cp.end())continue;for(auto*c0:it->second){joins++;bool ok=true;for(int j=0;j<k;j++)if((*c0)[j]<lo[j]||(*c0)[j]>hi[j]){ok=false;break;}if(!ok)continue;V q(n);for(int j=0;j<k;j++){int f=((*a0)[j]+(*b0)[j]+(*c0)[j]-t[j])/2;q[j]=f;q[j+k]=(*b0)[j]-f;q[j+2*k]=(*a0)[j]-f;q[j+3*k]=t[j]-(*a0)[j]-(*b0)[j]+f;}out.push_back(move(q));}
  }
 }
 }
 sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());return cache.emplace(s,move(out)).first->second;
}

int can(int x){return min(x,x^2047);}
bool tri(int a,int b,int c){int t=a+b-c;return t%2==0&&t>=0&&t<=2*min(a,b)&&a+b-t/2<=82;}
bool ac(int rel){vector<int>X;for(int x=1023;x>=0;x--)if(!__builtin_parity(x&rel))X.push_back(x);assert(X.size()==512);
 for(int x:X){allowed[x].clear();if(!x){allowed[x]={82};continue;}int k=__builtin_popcount(x);k=min(k,11-k);int T=11-2*k;for(int w=2;w<=16;w+=4){int r=(w*w-2*T*T-46)/2;if(abs(r)<=82&&(!fixedR.count(x)||fixedR[x]==r))allowed[x].push_back(r);}if(allowed[x].empty())return false;}
 bool ch=true;while(ch){ch=false;for(int x:X)if(x){auto&old=allowed[x];for(int i=(int)old.size()-1;i>=0;i--){int a=(82-old[i])/2;bool ok=true;for(int y:X)if(y&&y!=x){int z=can(x^y);bool sup=false;for(int yy:allowed[y]){for(int zz:allowed[z])if(tri(a,(82-yy)/2,(82-zz)/2)){sup=true;break;}if(sup)break;}if(!sup){ok=false;break;}}if(!ok){old.erase(old.begin()+i);ch=true;}}if(old.empty())return false;}}
 return true;}
Sig signature(vector<int>bs,int g){vector<int>v={0};for(int x:bs){int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^x);}Sig s;for(int x:v)s.push_back(allowed[can(x)]);return s;}
V walsh(V v){for(int k=1;k<(int)v.size();k*=2)for(int i=0;i<(int)v.size();i+=2*k)for(int j=i;j<i+k;j++){int a=v[j],b=v[j+k];v[j]=a+b;v[j+k]=a-b;}return v;}
int expand(int x,int j){return (x&((1<<j)-1))|((x>>j)<<(j+1));}
bool audit(const Sig&s){int n=s.size(),d=__builtin_ctz(n);vector<vector<int>>slots(d);vector<H>L(d);
 for(int j=0;j<d;j++){Sig t;for(int i=0;i<n/2;i++){int x=expand(i,j);slots[j].push_back(x);t.push_back(s[x]);}const H&h=solve(t);if(h.empty())return false;for(auto&v:h)L[j].push_back(walsh(v));}
 V a(n,1000);using IX=unordered_map<V,vector<int>,Hv>;
 map<pair<int,int>,pair<vector<int>,IX>>idx;
 auto getidx=[&](int j,int mask)->pair<vector<int>,IX>&{auto key=make_pair(j,mask);auto it=idx.find(key);if(it!=idx.end())return it->second;vector<int>coords,ids;IX I;for(int i=0;i<n/2;i++)if((~slots[j][i])&mask)coords.push_back(i),ids.push_back(slots[j][i]);for(int l=0;l<(int)L[j].size();l++){V row;for(int i:coords)row.push_back(L[j][l][i]);I[row].push_back(l);}return idx.emplace(key,make_pair(move(ids),move(I))).first->second;};
 function<bool(int)>go=[&](int mask){if(mask==(1<<d)-1){for(int x:s.back()){a.back()=x;auto w=walsh(a);bool ok=true;for(int v:w)if(v<0||v%n){ok=false;break;}if(ok)return true;}a.back()=1000;return false;}
 int best=-1;const vector<int>*cand=nullptr;for(int j=0;j<d;j++)if(!(mask>>j&1)){auto&[ids,ix]=getidx(j,mask);V key;for(int i:ids)key.push_back(a[i]);auto it=ix.find(key);if(it==ix.end())return false;if(!cand||it->second.size()<cand->size())best=j,cand=&it->second;}
 vector<pair<int,int>>fresh;for(int i=0;i<n/2;i++)if(a[slots[best][i]]==1000)fresh.emplace_back(i,slots[best][i]);
 for(int z:*cand){for(auto[i,u]:fresh)a[u]=L[best][z][i];if(go(mask|(1<<best)))return true;}
 for(auto[i,u]:fresh)a[u]=1000;return false;};
 return go(0);
}

int main(){string type;int done=0;while(cin>>type){int w,h,n76,n68,n52,n28;cin>>w>>h>>n76>>n68>>n52>>n28;if(type=="LIVE"){int c;cin>>c;continue;}int z=11-w,rel=((1<<w)-1)<<z;fixedR.clear();for(int i=0;i<z;i++)fixedR[1<<i]=i<h?-54:-6;int j=z+1;for(auto [n,d]:vector<pair<int,int>>{{n76,76},{n68,68},{n52,52},{n28,28}})for(int k=0;k<n;k++,j++)fixedR[can((1<<z)|(1<<j))]=82-2*d;
 bool ok=ac(rel);if(type=="ACBAD"){assert(!ok);}else{assert(type=="BAD"&&ok);int d;cin>>d;vector<int>b(d);for(int&x:b)cin>>x;cache.clear();assert(!audit(signature(b,0)));}
 done++;cout<<"PASS "<<w<<" "<<h<<" "<<n76<<" "<<n68<<" "<<n52<<" "<<n28<<endl;}cout<<"total "<<done<<endl;}
