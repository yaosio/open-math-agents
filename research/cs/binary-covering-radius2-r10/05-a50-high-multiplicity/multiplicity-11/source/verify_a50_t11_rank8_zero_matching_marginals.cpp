#include<bits/stdc++.h>
using namespace std;using V=vector<int16_t>;using H=vector<V>;using Sig=vector<V>;struct Hv{size_t operator()(const V&a)const{size_t h=0;for(int x:a)h=h*1315423911u+(uint16_t)x+1;return h;}};struct Hs{size_t operator()(const Sig&s)const{size_t h=0;for(auto&v:s)h=h*1000003+Hv{}(v);return h;}};unordered_map<Sig,H,Hs>cache;int SM,LG,HG;map<int,int>fixedR0;set<int>fixedR1;map<int,pair<int,int>>fixedBoth;vector<V> allowed(2048);long long capcells=0;
void push(H&r,V&&q){r.push_back(move(q));if(r.size()>400000)throw runtime_error("hist cap");}
H liftGiven(const V&h,const Sig&upper){int half=h.size()/2;vector<H>layers;for(auto&choices:upper){H v;for(int i=0;i<(int)choices.size();i+=2)v.push_back(V{choices[i],choices[i+1]});layers.push_back(move(v));}int step=1;
 while(step<half){int k=2*step;V bound(2*k);for(int j=0;j<2*k;j++)for(int i=j;i<2*half;i+=2*k)bound[j]+=h[i];vector<H>newl;for(int i=0;i<(int)layers.size();i+=2){H r;for(auto&a:layers[i])for(auto&b:layers[i+1]){V q(2*k);bool ok=true;for(int j=0;j<k;j++){int x=a[j]+b[j],y=a[j]-b[j];if(abs(x)>2*bound[j]||abs(y)>2*bound[j+k]||(x-2*bound[j])%4||(y-2*bound[j+k])%4){ok=false;break;}q[j]=x/2;q[j+k]=y/2;}if(ok)push(r,move(q));}if(r.empty())return {};newl.push_back(move(r));}layers=move(newl);step*=2;}
 H out;if(layers.empty())return out;for(auto&b:layers[0]){V q(4*half);bool ok=true;for(int j=0;j<2*half;j++){if(abs(b[j])>h[j]||(b[j]-h[j])%2){ok=false;break;}q[j]=(h[j]+b[j])/2;q[j+2*half]=(h[j]-b[j])/2;}if(ok)push(out,move(q));}return out;}
const H&solve(const Sig&s){auto it=cache.find(s);if(it!=cache.end())return it->second;if(capcells>25000000)throw runtime_error("cache cap");int n=s.size();H out;if(n==1){out.push_back(V{(int16_t)SM,(int16_t)LG});return cache.emplace(s,move(out)).first->second;}
 if(n<=8){int half=n/2;Sig lo(s.begin(),s.begin()+half),hi(s.begin()+half,s.end());const H&older=solve(lo);for(auto&h:older){auto q=liftGiven(h,hi);for(auto&v:q)push(out,move(v));}}
 else{int k=n/4,m=2*k;Sig a(s.begin(),s.begin()+2*k),b(s.begin(),s.begin()+k),c=b;b.insert(b.end(),s.begin()+2*k,s.begin()+3*k);c.insert(c.end(),s.begin()+3*k,s.end());
 const H&A=solve(a);if(A.empty())return cache.emplace(s,move(out)).first->second;const H&B=solve(b);if(B.empty())return cache.emplace(s,move(out)).first->second;const H&C=solve(c);if(C.empty())return cache.emplace(s,move(out)).first->second;
 using G=unordered_map<V,vector<const V*>,Hv>;auto group=[&](const H&L){G g;for(auto&v:L){V t(m);for(int i=0;i<m;i++)t[i]=v[i]+v[i+m];g[t].push_back(&v);}return g;};G aa=group(A),bb=group(B),cc=group(C);
 for(auto&[t,aa0]:aa){auto ib=bb.find(t),ic=cc.find(t);if(ib==bb.end()||ic==cc.end())continue;auto&bb0=ib->second;auto&cc0=ic->second;unordered_map<uint64_t,vector<const V*>>cp;for(auto*c0:cc0){uint64_t z=0;for(int j=0;j<m;j++)z|=uint64_t((*c0)[j]&1)<<j;cp[z].push_back(c0);}
  for(auto*a0:aa0)for(auto*b0:bb0){V lo(m),hi(m);uint64_t par=0;for(int j=0;j<m;j++){lo[j]=abs(t[j]-(*a0)[j]-(*b0)[j]);hi[j]=t[j]-abs((*a0)[j]-(*b0)[j]);par|=uint64_t(lo[j]&1)<<j;}
   auto it=cp.find(par);if(it==cp.end())continue;for(auto*c0:it->second){bool ok=true;for(int j=0;j<m;j++)if((*c0)[j]<lo[j]||(*c0)[j]>hi[j]){ok=false;break;}if(!ok)continue;V q(2*n);for(int j=0;j<m;j++){int f=((*a0)[j]+(*b0)[j]+(*c0)[j]-t[j])/2;q[j]=f;q[j+m]=(*b0)[j]-f;q[j+2*m]=(*a0)[j]-f;q[j+3*m]=t[j]-(*a0)[j]-(*b0)[j]+f;}push(out,move(q));}}
 }}
 sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());capcells+=out.size()*2*n;return cache.emplace(s,move(out)).first->second;
}
bool exists(const Sig&s){int n=s.size();if(n<=8)return !solve(s).empty();int k=n/4,m=2*k;Sig common(s.begin(),s.begin()+k),a(s.begin()+k,s.begin()+2*k),b(s.begin()+2*k,s.begin()+3*k),c(s.begin()+3*k,s.end());const H&T=solve(common);if(T.empty())return false;bool unknown=false;for(auto&t:T){try{H A=liftGiven(t,a);if(A.empty())continue;H B=liftGiven(t,b);if(B.empty())continue;H C=liftGiven(t,c);if(C.empty())continue;if(A.size()>C.size())swap(A,C);if(B.size()>C.size())swap(B,C);
 unordered_map<uint64_t,vector<const V*>>cp;for(auto&c0:C){uint64_t z=0;for(int j=0;j<m;j++)z|=uint64_t(c0[j]&1)<<j;cp[z].push_back(&c0);}
 for(auto&a0:A)for(auto&b0:B){V lo(m),hi(m);uint64_t par=0;for(int j=0;j<m;j++){lo[j]=abs(t[j]-a0[j]-b0[j]);hi[j]=t[j]-abs(a0[j]-b0[j]);par|=uint64_t(lo[j]&1)<<j;}auto it=cp.find(par);if(it==cp.end())continue;for(auto*c0:it->second){bool ok=true;for(int j=0;j<m;j++)if((*c0)[j]<lo[j]||(*c0)[j]>hi[j]){ok=false;break;}if(ok)return true;}}
 }catch(exception&e){unknown=true;}}if(unknown)throw runtime_error("lift cap");return false;}
V options(int k,int g){V a;int x=11-2*k;for(int w=0;w<=16;w+=2)if(w%4==(g?0:2)){int r=(w*w-2*x*x-46)/2;if(abs(r)<=82)a.push_back(r);}return a;}

bool tri(int a,int b,int c,int n){int d=a+b-c;return d%2==0&&d>=0&&d<=2*min(a,b)&&a+b-d/2<=n;}
bool ac(int a,int b){int U=(1<<a)-1,VV=((1<<b)-1)<<a;vector<int>X;for(int x=(1<<(a+b))-1;x>=0;x--)if(!__builtin_parity(x&U)&&!__builtin_parity(x&VV))X.push_back(x);assert(X.size()==256);
 for(int x:X){allowed[x].clear();if(x==0){allowed[x]={18,64};continue;}int w=__builtin_popcount(x);w=min(w,11-w);for(int r:options(w,0))for(int s:options(w,0)){if((r+s-36)%4||(r-s-128)%4||abs(r+s)>36||abs(r-s)>128)continue;int x0=(r+s)/2,x1=(r-s)/2;if(fixedR0.count(x)&&fixedR0[x]!=x0)continue;if(fixedR1.count(x)&&x1<0)continue;if(fixedBoth.count(x)&&fixedBoth[x]!=make_pair(x0,x1))continue;allowed[x].push_back(x0);allowed[x].push_back(x1);}if(allowed[x].empty())return false;}
 bool change=true;while(change){change=false;for(int x:X)if(x){auto&old=allowed[x];for(int i=(int)old.size()-2;i>=0;i-=2){int ax=(18-old[i])/2,bx=(64-old[i+1])/2;bool ok=true;
  for(int y:X)if(y&&y!=x){bool support=false;auto&Y=allowed[y];auto&Z=allowed[x^y];for(int j=0;j<(int)Y.size()&&!support;j+=2)for(int k=0;k<(int)Z.size();k+=2)if(tri(ax,(18-Y[j])/2,(18-Z[k])/2,18)&&tri(bx,(64-Y[j+1])/2,(64-Z[k+1])/2,64)){support=true;break;}if(!support){ok=false;break;}}
  if(!ok){old.erase(old.begin()+i,old.begin()+i+2);change=true;}
 }if(old.empty())return false;}}return true;}
Sig signature(vector<int>bs,int g){vector<int>v={0};for(int x:bs){int n=v.size();for(int i=0;i<n;i++)v.push_back(v[i]^x);}Sig s;for(int x:v)s.push_back(allowed[x]);return s;}
void init(int a,int b,int ma,int mb){fixedR0.clear();fixedR1.clear();fixedBoth.clear();for(auto [of,w,m]:vector<tuple<int,int,int>>{{0,a,ma},{a,b,mb}})for(int i=0;i<w;i++)for(int j=i+1;j<w;j++){int x=(1<<(of+i))|(1<<(of+j));fixedR0[x]=(i%2==0&&j==i+1&&i/2<m)?-14:2;fixedR1.insert(x);}}
V walshPair(V v){int n=v.size()/2;for(int k=1;k<n;k*=2)for(int i=0;i<n;i+=2*k)for(int j=i;j<i+k;j++)for(int h=0;h<2;h++){int a=v[2*j+h],b=v[2*(j+k)+h];v[2*j+h]=a+b;v[2*(j+k)+h]=a-b;}return v;}
int expand(int x,int j){return (x&((1<<j)-1))|((x>>j)<<(j+1));}
bool audit(const Sig&s){int n=s.size(),d=__builtin_ctz(n);vector<vector<int>>slots(d);vector<H>L(d);
 for(int j=0;j<d;j++){Sig t;for(int i=0;i<n/2;i++){int x=expand(i,j);slots[j].push_back(x);t.push_back(s[x]);}const H&h=solve(t);if(h.empty())return false;for(auto&v:h)L[j].push_back(walshPair(v));}
 V a(2*n,1000);using IX=unordered_map<V,vector<int>,Hv>;map<pair<int,int>,pair<vector<int>,IX>>idx;
 auto getidx=[&](int j,int mask)->pair<vector<int>,IX>&{auto key=make_pair(j,mask);auto it=idx.find(key);if(it!=idx.end())return it->second;vector<int>coords,ids;IX I;for(int i=0;i<n/2;i++)if((~slots[j][i])&mask){coords.push_back(2*i);coords.push_back(2*i+1);ids.push_back(2*slots[j][i]);ids.push_back(2*slots[j][i]+1);}for(int l=0;l<(int)L[j].size();l++){V row;for(int i:coords)row.push_back(L[j][l][i]);I[row].push_back(l);}return idx.emplace(key,make_pair(move(ids),move(I))).first->second;};
 function<bool(int)>go=[&](int mask){if(mask==(1<<d)-1){for(int i=0;i<(int)s.back().size();i+=2){a[2*n-2]=s.back()[i];a[2*n-1]=s.back()[i+1];auto w=walshPair(a);bool ok=true;for(int v:w)if(v<0||v%n){ok=false;break;}if(ok)return true;}a[2*n-2]=a[2*n-1]=1000;return false;}
 int best=-1;const vector<int>*cand=nullptr;for(int j=0;j<d;j++)if(!(mask>>j&1)){auto&[ids,ix]=getidx(j,mask);V key;for(int i:ids)key.push_back(a[i]);auto it=ix.find(key);if(it==ix.end())return false;if(!cand||it->second.size()<cand->size())best=j,cand=&it->second;}
 vector<pair<int,int>>fresh;for(int i=0;i<n/2;i++)for(int h=0;h<2;h++)if(a[2*slots[best][i]+h]==1000)fresh.emplace_back(2*i+h,2*slots[best][i]+h);
 for(int z:*cand){for(auto[i,u]:fresh)a[u]=L[best][z][i];if(go(mask|(1<<best)))return true;}for(auto[i,u]:fresh)a[u]=1000;return false;};
 return go(0);
}

int main(int argc,char**argv){SM=18;LG=64;HG=0;string type;int cnt=0;bool marg=argc>1;vector<vector<pair<int,int>>>P;vector<int>ids;if(marg){ifstream in(argv[1]);int n;in>>n;P.resize(n,vector<pair<int,int>>(5));for(auto&v:P)for(auto&[a,b]:v)in>>a>>b;vector<int>X={0};for(int b:{3,5,9,17}){int n=X.size();for(int i=0;i<n;i++)X.push_back(X[i]^b);}for(int x:X)if(__builtin_popcount(x)==4)ids.push_back(x);}
 while(cin>>type){int a,b,ma,mb;if(marg){cin>>ma>>mb;a=b=5;init(a,b,0,0);for(int i=0;i<5;i++){fixedBoth[ids[i]]=P[ma][i];fixedBoth[ids[i]<<5]=P[mb][i];}}else{cin>>a>>b>>ma>>mb;init(a,b,ma,mb);}
 if(type=="LIVE"){int c;cin>>c;assert(!marg&&a==5&&b==5&&ma==0&&mb==0);continue;}
 bool feasible=ac(a,b);if(type=="ACBAD"){assert(!feasible);}else{assert(type=="BAD"&&feasible);int d;cin>>d;vector<int>bs(d);for(int&x:bs)cin>>x;cache.clear();capcells=0;assert(!audit(signature(bs,0)));}
 cnt++;cout<<"PASS "<<a<<" "<<b<<" "<<ma<<" "<<mb<<" "<<type<<endl;
 }cout<<"total "<<cnt<<endl;}
