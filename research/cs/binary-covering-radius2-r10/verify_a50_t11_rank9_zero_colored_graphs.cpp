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



using G=vector<vector<int>>;
G decode(uint64_t hi,uint64_t lo,int m){__uint128_t x=(__uint128_t(hi)<<64)|lo;G g(m,vector<int>(m));int k=0;for(int i=0;i<m;i++)for(int j=0;j<i;j++){g[i][j]=g[j][i]=int((x>>k)&3);k+=2;}return g;}
int ds[]={28,52,68,76};
bool valid(const G&g){int n=g.size(),high=0,high3=0;for(int i=0;i<n;i++){int count=0;set<int>low;bool h3=false;for(int j=0;j<n;j++)if(i!=j){if(g[i][j]>=2){count++;high++;if(g[i][j]==3)h3=true,high3++;}else low.insert(g[i][j]);}if(count>1||(h3&&low.size()>1))return false;}if(high3&&high>2)return false;
for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){int a=ds[g[i][j]],b=ds[g[i][k]],c=ds[g[j][k]];if(!tri(a,b,c))return false;}return true;}
bool psd2(const G&g){int n=g.size();__int128 a[10][10]={},prev=1;for(int i=0;i<n;i++)for(int j=0;j<n;j++)a[i][j]=i==j?82:82-2*ds[g[i][j]];for(int i=n-1;i>=0;i--){auto p=a[i][i];if(p<0)return false;if(p==0){for(int j=0;j<i;j++)if(a[i][j]!=0)return false;continue;}for(int j=0;j<i;j++)for(int k=0;k<i;k++){auto z=p*a[j][k]-a[j][i]*a[i][k];assert(z%prev==0);a[j][k]=z/prev;}prev=p;}return true;}
vector<array<int,4>> labels(const G&g){vector<array<int,4>> L(g.size());for(int i=0;i<(int)g.size();i++)for(int j=0;j<(int)g.size();j++)if(i!=j)L[i][g[i][j]]++;return L;}
bool iso(const G&a,const G&b){auto x=labels(a),y=labels(b);auto xx=x,yy=y;sort(xx.begin(),xx.end());sort(yy.begin(),yy.end());if(xx!=yy)return false;int n=a.size();vector<int>p(n,-1);function<bool(int)>go=[&](int used){if(used==(1<<n)-1)return true;int u=-1;vector<int>best;for(int i=0;i<n;i++)if(p[i]<0){vector<int>c;for(int j=0;j<n;j++)if(!(used>>j&1)&&x[i]==y[j]){bool ok=true;for(int k=0;k<n;k++)if(p[k]>=0&&a[i][k]!=b[j][p[k]]){ok=false;break;}if(ok)c.push_back(j);}if(c.empty())return false;if(u<0||c.size()<best.size())u=i,best=move(c);}for(int v:best){p[u]=v;if(go(used|(1<<v)))return true;p[u]=-1;}return false;};return go(0);}
bool has(const vector<G>&L,const G&g){for(auto&h:L)if(iso(h,g))return true;return false;}
G del(const G&g,int t){int n=g.size();G h(n-1,vector<int>(n-1));for(int i=0,u=0;i<n;i++)if(i!=t){for(int j=0,v=0;j<n;j++)if(j!=t)h[u][v++]=g[i][j];u++;}return h;}
Sig sig(const G&g){int n=g.size();Sig s(1<<(n-1));s[0]={82};for(int i=1;i<(int)s.size();i++){int x=(i<<1)|__builtin_parity(i),k=__builtin_popcount(x),T=11-2*min(k,11-k);if(k==2){int u=__builtin_ctz(x),v=__builtin_ctz(x&(x-1));s[i]={int16_t(82-2*ds[g[u][v]])};}else for(int w=2;w<=16;w+=4){int r=(w*w-2*T*T-46)/2;if(abs(r)<=82)s[i].push_back(r);}}return s;}
bool ac2(Sig&s){bool ch=true;while(ch){ch=false;for(int i=s.size()-1;i>=1;i--){auto&v=s[i];for(int p=v.size()-1;p>=0;p--){bool ok=true;for(int j=s.size()-1;j>=1;j--)if(j!=i){bool sup=false;for(int x:s[j])for(int y:s[i^j])if(tri((82-v[p])/2,(82-x)/2,(82-y)/2))sup=true;if(!sup){ok=false;break;}}if(!ok){v.erase(v.begin()+p);ch=true;}}if(v.empty())return false;}}return true;}
int main(){vector<G>L[11];L[1].push_back(G(1,vector<int>(1)));int m;uint64_t hi,lo;while(cin>>m>>hi>>lo)L[m].push_back(decode(hi,lo,m));for(m=2;m<=10;m++){vector<G>bad;long long candidates=0;for(auto&a:L[m-1]){G g=a;for(auto&v:g)v.push_back(0);g.push_back(vector<int>(m));for(int x=0;x<(1<<(2*(m-1)));x++){for(int j=0;j<m-1;j++)g[m-1][j]=g[j][m-1]=(x>>(2*j))&3;if(!valid(g))continue;bool hereditary=true;for(int j=0;j<m-1;j++)if(!has(L[m-1],del(g,j))){hereditary=false;break;}if(!hereditary||has(L[m],g)||has(bad,g))continue;if(!psd2(g))continue;candidates++;assert(m>=5&&m<=7);auto s=sig(g);cache.clear();assert(!ac2(s)||!audit(s));bad.push_back(g);}}
cout<<"PASS "<<m<<" surviving "<<L[m].size()<<" independently excluded "<<candidates<<endl;}}
