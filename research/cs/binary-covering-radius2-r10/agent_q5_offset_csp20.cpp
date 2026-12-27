#include <bits/stdc++.h>
using namespace std;using U=uint32_t;const int R=20,H=10,L=10;
int Q[R],n[R],ld[L],slack[32],sizeG[32],freeid[R];U planes[H];vector<pair<int,int>> pairs[32];vector<int> gorder;
vector<int> shape[R],domain[32];vector<array<int8_t,32>> vals[32];vector<uint8_t> allowed[32];int F,N;int phase[32];long long nodes=0,tests=0,projReject=0,cap;bool stopped=false;auto start=chrono::steady_clock::now();
bool verify(){
 vector<int>P;
 for(int i=0;i<R;i++){int t=0;if(freeid[i]>=0)for(int k=0;k<5;k++)if(phase[1<<k]>>freeid[i]&1)t|=1<<k;for(int x:shape[i])P.push_back(Q[i]*32+(x^t));}
 bool hit[1024]={true};for(int i=0;i<(int)P.size();i++)for(int j=0;j<i;j++)hit[P[i]^P[j]]=true;
 for(int g=1;g<1024;g++)if(!hit[g]){cerr<<"ERROR projected inversion accepted but hole "<<g<<endl;return false;}
 cout<<"FOUND ";for(int x:P)cout<<x<<" ";cout<<endl;return true;
}
bool projection(const vector<int>& span){
 int m=span.size();for(int g:gorder){int a[32];a[0]=sizeG[g];for(int i=1;i<m;i++)a[i]=vals[span[i]][phase[span[i]]][g];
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
  int repr=ch;for(int x:span)if(domain[x^ch].size()<domain[repr].size())repr=x^ch;
  vector<int>w;for(int v:domain[repr]){
   bool ok=true;for(int x:span)if(!allowed[x^repr][phase[x]^v]){ok=false;break;}if(ok)w.push_back(v);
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
int main(int argc,char**argv){cap=atoll(argv[1]);for(int&q:Q)cin>>q;for(U&p:planes)cin>>p;for(int&d:ld)cin>>d;for(int i=0;i<R;i++){if(i<H){for(U z=planes[i];z;z&=z-1)shape[i].push_back(__builtin_ctz(z));assert(shape[i].size()==3);}else shape[i]={0,ld[i-H]};n[i]=shape[i].size();}
 // fix affine phase on six independent quotient labels
 fill(freeid,freeid+R,-2);freeid[0]=-1;U span=1;for(int i=1;i<R;i++){int x=Q[i]^Q[0];if(span>>x&1u)continue;U s=span;for(U z=span;z;z&=z-1)s|=1u<<(__builtin_ctz(z)^x);span=s;freeid[i]=-1;}
 assert(span==~0u);F=0;for(int i=0;i<R;i++)if(freeid[i]==-2)freeid[i]=F++;N=1<<F;assert(F==14);
 for(int i=0;i<R;i++)for(int j=0;j<i;j++){int g=Q[i]^Q[j];pairs[g].push_back({i,j});sizeG[g]+=n[i]*n[j];}for(int g=1;g<32;g++){slack[g]=sizeG[g]-32;assert(slack[g]>=0);gorder.push_back(g);}sort(gorder.begin(),gorder.end(),[](int a,int b){return slack[a]<slack[b];});
 struct Term{int mask,coeff;};vector<Term> terms[32];
 for(int ch=1;ch<32;ch++){
  int b[R]={};for(int i=0;i<R;i++)for(int x:shape[i])b[i]+=__builtin_parity(ch&x)?-1:1;
  for(int g=1;g<32;g++){terms[g].clear();for(auto[i,j]:pairs[g])if(b[i]*b[j])terms[g].push_back({(freeid[i]>=0?1<<freeid[i]:0)^(freeid[j]>=0?1<<freeid[j]:0),b[i]*b[j]});}
  allowed[ch].assign(N,0);vals[ch].resize(N);
  for(int p=0;p<N;p++){bool ok=true;array<int8_t,32>a{};for(int g:gorder){int d=0;for(auto T:terms[g])d+=__builtin_parity(p&T.mask)?-T.coeff:T.coeff;if(abs(d)>slack[g]){ok=false;break;}a[g]=d;}if(ok){domain[ch].push_back(p);allowed[ch][p]=1;vals[ch][p]=a;}}
  cout<<"char "<<ch<<" phases "<<domain[ch].size()<<endl;if(domain[ch].empty()){cout<<"UNSAT single character "<<ch<<endl;return 0;}
 }
 phase[0]=0;bool ok=dfs({0});cout<<"done "<<ok<<" stopped "<<stopped<<" nodes "<<nodes<<" tests "<<tests<<" projReject "<<projReject<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
