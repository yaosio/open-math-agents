#include <bits/stdc++.h>
using namespace std;
int n,L,B[32],X[32],Y[32],T[32],sgn[32][32],g,ord[32];
pair<int,int> typ[32][8];int nt[32],limit;
long long bn,bpass,yt,pass;
map<int,long long> spectrum;
map<tuple<int,int,int,int>,long long> prof;
const long long cap=50000000;bool stopped=false;
using R=array<int,8>;using RR=array<int,16>;
set<pair<R,R>> roots;
vector<array<int,8>> group;
void initgroup(){
 for(int a=1;a<8;a++)for(int b=1;b<8;b++)for(int c=1;c<8;c++){
  array<int,8> p={0,a,b,a^b,c,a^c,b^c,a^b^c};
  set<int> v(p.begin(),p.end());if(v.size()==8)group.push_back(p);
 }
}
void record(){
 R r,t;copy(B,B+8,r.begin());copy(T,T+8,t.begin());
 pair<R,R> best={r,t};
 for(auto p:group){
  R a,b;
  for(int i=0;i<8;i++){a[i]=r[p[i]];b[i]=t[p[i]];}
  best=min(best,make_pair(a,b));
 }
 roots.insert(best);
}
int wal(const RR&a,int k){int s=0;for(int j=0;j<16;j++)s+=__builtin_parity(j&k)?-a[j]:a[j];return s;}
vector<pair<int,RR>> halves(const R&a){
 vector<pair<int,RR>> out;RR p;int v[8];
 function<void(int)> go=[&](int i){
  if(i==8){for(int j=0;j<8;j++){p[j]=a[j]-v[j];p[j+8]=v[j];}out.push_back({v[0]-1,p});return;}
  for(v[i]=(i==0?1:0);v[i]<=a[i]-(i==0?6:0);v[i]++)go(i+1);
 };
 go(0);return out;
}
set<pair<int,int>> refinements(const R&b,const R&t,int slack){
 int subcost=0,gg=0;
 for(int i=0;i<8;i++)if(t[i]%2)gg^=i;
 for(int k=1;k<8;k++){
  int x=0,y=0;for(int j=0;j<8;j++){int s=__builtin_parity(j&k)?-1:1;x+=s*b[j];y+=s*t[j];}
  int yn=__builtin_parity(gg&k)?-y:y;
  subcost+=(x*x-4*((x&3)==2))*(yn-3)*(yn+1)/512;
 }
 if(subcost>slack)return {};
 auto B=halves(b),T=halves(t);
 vector<RR> BT,TT;vector<int> TG;
 for(auto [_,a]:B){RR r;for(int i=0;i<16;i++)r[i]=wal(a,i);BT.push_back(r);}
 for(auto [_,a]:T){RR r;for(int i=0;i<16;i++)r[i]=wal(a,i);TT.push_back(r);int g=0;for(int i=0;i<16;i++)if(a[i]%2)g^=i;TG.push_back(g);}
 set<pair<int,int>> rows;
 for(int i=0;i<(int)B.size();i++)for(int j=0;j<(int)T.size();j++){
  if(rows.count({B[i].first,T[j].first}))continue;
  bool good=true;int used=subcost;
  for(int k=8;k<16;k++){
   int x=BT[i][k],y=TT[j][k],yn=__builtin_parity(TG[j]&k)?-y:y;
   if(abs(x)+abs(y)>13||abs(x*y)>46){good=false;break;} used+=(x*x-4*((x&3)==2))*(yn-3)*(yn+1)/512;if(used>slack){good=false;break;}
  }
  if(!good)continue;
  for(int k=0;k<16;k++){int r=0;for(int a=0;a<16;a++)r+=B[i].second[a]*T[j].second[a^k];if(r<32+(k==0?21:k==8?6:0)){good=false;break;}}
  if(good)rows.insert({B[i].first,T[j].first});
 }
 return rows;
}

void genY(int i,int budget){
 if(stopped)return;
 if(i==n){
  if(++yt>cap){stopped=true;return;}
  for(int j=0;j<n;++j){int s=31;for(int k=1;k<n;++k)s+=sgn[j][k]*Y[k];if(s<0||s%n)return;T[j]=s/n;}
  if(T[0]<7)return;
  int centroid=0;for(int j=0;j<n;++j)if(T[j]%2)centroid^=j;if(centroid!=g)return;
  int r0=0;for(int j=0;j<n;++j)r0+=B[j]*T[j];
  if(r0<512/n+L||r0>512/n+46||B[0]*T[0]>r0)return;
  for(int j=1;j<n;++j){int r=0;for(int k=0;k<n;++k)r+=B[k]*T[k^j];if(r<512/n)return;}
  if(n==8)record();pass++;spectrum[limit-budget]++;prof[{B[0],T[0],r0-512/n,limit-budget}]++;return;
 }
 int k=ord[i];
 for(int j=0;j<nt[k];j++)if(typ[k][j].second<=budget){Y[k]=typ[k][j].first;genY(i+1,budget-typ[k][j].second);}
}
void genB(int i,int r){
 if(stopped)return;
 if(i==n-1){
  B[i]+=r;bn++;
  bool good=true;
  for(int j=1;j<n;++j){int s=0;for(int k=0;k<n;++k)s+=sgn[j][k]*B[k];if(s==0||abs(s)>12){good=false;break;}X[j]=s;}
  if(good){bpass++;
   for(g=0;g<n&&!stopped;g++){
    bool ok=true;int minimum=0;
    for(int j=1;j<n;++j){
     nt[j]=0;int x=X[j],best=999;
     for(int y=-13+abs(x);y<=13-abs(x);y++){
      if(x*y<2*L-46||x*y>46)continue;
      int yn=y*sgn[g][j];if((yn&3)!=3)continue;
      int p=(x*x-4*((x&3)==2))*(yn-3)*(yn+1);assert(p%512==0&&p>=0);p/=512;
      if(p>limit)continue;typ[j][nt[j]++]={y,p};best=min(best,p);
     }
     if(!nt[j]||(minimum+=best)>limit){ok=false;break;}
    }
    if(ok){for(int j=1;j<n;++j)ord[j]=j;sort(ord+1,ord+n,[](int a,int b){return nt[a]<nt[b];});genY(1,limit);}
   }
  }
  B[i]-=r;return;
 }
 for(int j=0;j<=r&&!stopped;j++){B[i]+=j;genB(i+1,r-j);B[i]-=j;}
}

using RS=set<pair<int,int>>;
vector<RS> local(int p,int q,int E){
 vector<RS> out;
 if(p+q>3)return out;
 vector<int> X={1,2,4,8,16,32,64};vector<int> V;
 for(int i=0;i<128;i++)if(__builtin_popcount(i)>=3&&__builtin_parity(i))V.push_back(i);
 vector<int> a,b;
 function<void(int,int)> go=[&](int j,int low){
  if(j==p+q){
   vector<int>A=X,T=X;A.insert(A.end(),a.begin(),a.end());T.insert(T.end(),b.begin(),b.end());
   vector<int> c(128);for(int x:A)for(int y:T)c[x^y]++;
   int ex=0;for(int i=0;i<128;i++){if(c[i]>7)return;ex+=max(0,c[i]-1);}
   if(ex>E)return;
   RS rows;
   for(int i=0;i<7;i++){int u=0,v=0;for(int z:a)u+=(z>>i)&1;for(int z:b)v+=(z>>i)&1;rows.insert({u,v});}
   if(find(out.begin(),out.end(),rows)==out.end())out.push_back(rows);
   return;
  }
  bool firstT=(j==p);if(firstT)low=0;
  for(int k=low;k<(int)V.size();k++){
   if(j>=p&&find(a.begin(),a.end(),V[k])!=a.end())continue;
   auto &vv=j<p?a:b;vv.push_back(V[k]);go(j+1,k+1);vv.pop_back();
  }
 };
 go(0,0);return out;
}
int main(){
 initgroup();for(auto [d,l]:vector<pair<int,int>>{{6,27}}){
  n=1<<(9-d);L=l;limit=56;bn=bpass=yt=pass=0;stopped=false;spectrum.clear();prof.clear();fill(B,B+32,0);
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)sgn[i][j]=__builtin_parity(i&j)?-1:1;
  for(int i=1;i<n;i*=2)B[i]=1;
  auto now=chrono::steady_clock::now();
  for(B[0]=7;B[0]<=18-(9-d)&&!stopped;++B[0])genB(1,18-B[0]-(9-d));
  cout<<d<<" L "<<L<<" B "<<bn<<" Bpass "<<bpass<<" Y "<<yt<<" valid "<<pass<<" stopped "<<stopped<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
  for(auto [p,v]:spectrum)cout<<"cost "<<p<<" "<<v<<"; ";cout<<endl;
  for(int slack:{56}){
   long long rem=0,localpass=0;
   for(auto [b,t]:roots){
    int p=b[0]-7,q=t[0]-7,E=-64;for(int i=0;i<8;i++)E+=b[i]*t[i];
    auto L=local(p,q,E);if(L.empty())continue;localpass++;
    auto rows=refinements(b,t,slack);bool good=false;
    for(auto &need:L)if(includes(rows.begin(),rows.end(),need.begin(),need.end()))good=true;
    if(good){rem++;cout<<"KEEP ";for(int x:b)cout<<x<<",";cout<<" / ";for(int x:t)cout<<x<<",";cout<<" e "<<E<<" rows ";for(auto [a,c]:rows)cout<<a<<":"<<c<<" ";cout<<endl;}
   }
   cout<<"slack "<<slack<<" root profiles "<<roots.size()<<" localpass "<<localpass<<" rem "<<rem<<endl;
  }
  if(!stopped)for(auto [k,v]:prof){auto [b,t,e,p]=k;cout<<b<<" "<<t<<" "<<e<<" "<<p<<" "<<v<<"\n";}
 }
}
