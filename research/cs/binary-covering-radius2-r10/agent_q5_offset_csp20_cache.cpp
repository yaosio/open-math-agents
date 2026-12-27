#include <bits/stdc++.h>
using namespace std;using U=uint32_t;const int R=20,H=10,L=10;
int Q[R],n[R],ld[L],slack[32],sizeG[32],freeid[R];U planes[H];vector<pair<int,int>> pairs[32];vector<int> gorder;
vector<int> shape[R];struct Table{vector<int> domain,lookup;vector<array<int8_t,32>> vals;};unordered_map<U,unique_ptr<Table>> cache;Table* cur[32];int F,N;int phase[32];long long nodes=0,tests=0,projReject=0,cap;bool stopped=false;auto start=chrono::steady_clock::now();
bool verify(){
 vector<int>P;
 for(int i=0;i<R;i++){int t=0;if(freeid[i]>=0)for(int k=0;k<5;k++)if(phase[1<<k]>>freeid[i]&1)t|=1<<k;for(int x:shape[i])P.push_back(Q[i]*32+(x^t));}
 bool hit[1024]={true};for(int i=0;i<(int)P.size();i++)for(int j=0;j<i;j++)hit[P[i]^P[j]]=true;
 for(int g=1;g<1024;g++)if(!hit[g]){cerr<<"ERROR projected inversion accepted but hole "<<g<<endl;return false;}
 cout<<"FOUND ";for(int x:P)cout<<x<<" ";cout<<endl;return true;
}
bool projection(const vector<int>& span){
 int m=span.size();for(int g:gorder){int a[32];a[0]=sizeG[g];for(int i=1;i<m;i++)a[i]=cur[span[i]]->vals[cur[span[i]]->lookup[phase[span[i]]]][g];
  for(int k=1;k<m;k*=2)for(int j=0;j<m;j+=2*k)for(int l=0;l<k;l++){int x=a[j+l],y=a[j+l+k];a[j+l]=x+y;a[j+l+k]=x-y;}
  for(int i=0;i<m;i++)if(a[i]<32){++projReject;return false;}
 }return true;
}
bool dfs(vector<int> span){
 if(++nodes>cap){stopped=true;return false;}if(span.size()==32)return verify();
 bool visited[32]={};int best=-1;vector<int>bv;for(int x:span)visited[x]=true;
 for(int ch=1;ch<32;ch++)if(!visited[ch]){
  for(int x:span)visited[x^ch]=true;
  // Choose a convenient representative of this extension coset, smallest domain.
  int repr=ch;for(int x:span)if(cur[x^ch]->domain.size()<cur[repr]->domain.size())repr=x^ch;
  vector<int>w;for(int v:cur[repr]->domain){
   bool ok=true;for(int x:span)if(cur[x^repr]->lookup[phase[x]^v]<0){ok=false;break;}if(ok)w.push_back(v);
   if(best>=0&&w.size()>=bv.size())break;
  }
  if(w.empty())return false;
  if(best<0||w.size()<bv.size()){best=repr;bv=move(w);}
 }
 assert(best>=0);
 vector<int>S=span;for(int x:span)S.push_back(x^best);
 for(int v:bv){++tests;for(int x:span)phase[x^best]=phase[x]^v;if(!projection(S))continue;if(dfs(S))return true;if(stopped)return false;}
 return false;
}

struct Term{int mask,coeff;};
Table* lookup(U key){
 auto it=cache.find(key);if(it!=cache.end())return it->second.get();
 auto ptr=make_unique<Table>();auto&t=*ptr;t.lookup.assign(N,-1);
 int b[R];for(int i=0;i<R;i++)b[i]=i<H?((key>>i&1)?3:-1):((key>>i&1)?2:0);
 vector<Term> terms[32];
 for(int g=1;g<32;g++)for(auto[i,j]:pairs[g])if(b[i]*b[j])terms[g].push_back({(freeid[i]>=0?1<<freeid[i]:0)^(freeid[j]>=0?1<<freeid[j]:0),b[i]*b[j]});
 for(int p=0;p<N;p++){bool ok=true;array<int8_t,32>a{};for(int g:gorder){int d=0;for(auto T:terms[g])d+=__builtin_parity(p&T.mask)?-T.coeff:T.coeff;if(abs(d)>slack[g]){ok=false;break;}a[g]=d;}if(ok){t.lookup[p]=t.vals.size();t.vals.push_back(a);t.domain.push_back(p);}}
 auto res=cache.emplace(key,move(ptr));return res.first->second.get();
}
int main(int argc,char**argv){
 cap=atoll(argv[1]);for(int&q:Q)cin>>q;for(int&d:ld)cin>>d;int cases;cin>>cases;for(int i=0;i<R;i++)n[i]=i<H?3:2;
 fill(freeid,freeid+R,-2);freeid[0]=-1;U span=1;for(int i=1;i<R;i++){int x=Q[i]^Q[0];if(span>>x&1u)continue;U s=span;for(U z=span;z;z&=z-1)s|=1u<<(__builtin_ctz(z)^x);span=s;freeid[i]=-1;}
 assert(span==~0u);F=0;for(int i=0;i<R;i++)if(freeid[i]==-2)freeid[i]=F++;N=1<<F;assert(F==14);
 for(int i=0;i<R;i++)for(int j=0;j<i;j++){int g=Q[i]^Q[j];pairs[g].push_back({i,j});sizeG[g]+=n[i]*n[j];}for(int g=1;g<32;g++){slack[g]=sizeG[g]-32;assert(slack[g]>=0);gorder.push_back(g);}sort(gorder.begin(),gorder.end(),[](int a,int b){return slack[a]<slack[b];});
 long long totalnodes=0,totaltests=0,totalrej=0;int fail=0;
 for(int z=0;z<cases;z++){
  for(U&p:planes)cin>>p;for(int i=0;i<R;i++){shape[i].clear();if(i<H){for(U x=planes[i];x;x&=x-1)shape[i].push_back(__builtin_ctz(x));assert(shape[i].size()==3);}else shape[i]={0,ld[i-H]};}
  bool ok=true;for(int ch=1;ch<32;ch++){U key=0;for(int i=0;i<R;i++){bool yes=true;for(int x:shape[i])if(__builtin_parity(ch&x)){yes=false;break;}if(yes)key|=1u<<i;}cur[ch]=lookup(key);if(cur[ch]->domain.empty()){ok=false;break;}}
  if(ok){nodes=tests=projReject=0;stopped=false;phase[0]=0;if(dfs({0})){cout<<"case "<<z<<" verified"<<endl;return 0;}if(stopped){cout<<"CAP case "<<z<<" nodes "<<nodes<<endl;return 1;}totalnodes+=nodes;totaltests+=tests;totalrej+=projReject;}else ++fail;
  if(z%100==99)cerr<<"cases "<<z+1<<" cache "<<cache.size()<<" nodes "<<totalnodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 }
 cout<<"ALL UNSAT cases "<<cases<<" single-character fails "<<fail<<" cache "<<cache.size()<<" nodes "<<totalnodes<<" tests "<<totaltests<<" projReject "<<totalrej<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
