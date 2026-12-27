#include<bits/stdc++.h>
using namespace std;using I=long long;
constexpr I BIG=1LL<<60;
struct B{I lo4=BIG,hi4=-BIG,lo3=BIG,hi3=-BIG;};
B T[3][17][200]; vector<pair<I,I>> Dom[3][17][200];
struct Rec{int s,e;I f,g;};
int d[8],o[8],orig[8],norms[8],mask,pop;I Hlo[8],Hhi[8],L3[8],U3[8];
long long nodes=0,eligible=0,full=0,small=0,third=0,survive=0,canon=0,jointfail=0; vector<array<int,8>> G;
vector<vector<int>> Jlist;
int ch(int u,int h){return 1-2*(__builtin_popcount((unsigned)(u&h))&1);}
void update(int typ,int s,int e,I f,I g){
 if(s%128||e%128||abs(s/128)>8||e/128>=200)return;
 Dom[typ][s/128+8][e/128].push_back({g,f}); B &x=T[typ][s/128+8][e/128];x.lo4=min(x.lo4,f);x.hi4=max(x.hi4,f);x.lo3=min(x.lo3,g);x.hi3=max(x.hi3,g);
}
vector<Rec> build(int typ,int M,int root=0){
 vector<Rec> A;vector<int>W=(typ==0?vector<int>{1,-7,9}:vector<int>{-11,-3,5,13});vector<int>n(W.size());
 function<void(int,int)> gen=[&](int i,int L){
  if(i+1<(int)n.size()){for(int c=0;c<=L;c++){n[i]=c;gen(i+1,L-c);}return;}
  n[i]=L;Rec r{root,root*root,1LL*root*root*root*root,1LL*root*root*root};
  for(int j=0;j<(int)n.size();j++){I w=W[j],c=n[j];r.s+=c*w;r.e+=c*w*w;r.f+=c*w*w*w*w;r.g+=c*w*w*w;}
  A.push_back(r);
 };gen(0,M);return A;
}
void tables(){
 for(auto r:build(0,127,49))update(0,r.s,r.e,r.f,r.g);
 for(auto r:build(1,128))update(1,r.s,r.e,r.f,r.g);
 auto A=build(0,64),C=build(1,64);
 map<pair<int,int>,vector<Rec>> buckets;
 auto mod=[](int n){return (n%128+128)%128;};
 for(auto r:C)buckets[{mod(r.s),mod(r.e)}].push_back(r);
 for(auto r:A)for(auto s:buckets[{mod(-r.s),mod(-r.e)}])update(2,r.s+s.s,r.e+s.e,r.f+s.f,r.g+s.g);
}
bool canonical(){
 for(auto g:G){
  int m=0;array<int,8>dd{};for(int h=0;h<8;h++){m|=o[h]<<g[h];dd[g[h]]=d[h];}
  if(m<mask)return false;if(m>mask)continue;
  if(lexicographical_compare(dd.begin()+1,dd.end(),d+1,d+8))return false;
 }
 return true;
}
struct Row{int i;array<int,8>c;I rhs;};
bool joint(){
 vector<pair<I,I>> V[8];
 for(int u=0;u<8;u++)V[u]=Dom[u==0?0:u==4?1:2][orig[u]+8][norms[u]];
 vector<Row>rows;
 auto list=Jlist;list.push_back({0,1,2,3,4,5,6,7});
 for(auto J:list){
  int b=J.size(),M=1024/b,D=0;for(int h:J)D+=d[h];
  int ann=0;for(int u=0;u<8;u++){bool a=true;for(int h:J)if(ch(u,h)<0)a=false;if(a)ann|=1<<u;}
  I n0=49+2*D,base=-M*n0*n0-8LL*b*M*(1176-D)+4LL*b*b*M*(M-1),sumNorm=0;
  int seen=ann;for(int u=1;u<8;u++)if(!(seen>>u&1)){
   I n=49;for(int h:J)n+=2*ch(u,h)*d[h];sumNorm+=n*n;
   Row r{1,{},base+M*n*n};for(int v=0;v<8;v++)if(ann>>v&1){seen|=1<<(u^v);r.c[v]=-1;r.c[u^v]=1;}rows.push_back(r);
  }
  Row r{1,{},(b-1)*base+M*sumNorm};for(int u=0;u<8;u++)r.c[u]=(ann>>u&1)?1-b:1;rows.push_back(r);
 }
 Row high{1,{},1024LL*(49*49+4*(1023+2*153+9*153))};high.c.fill(1);rows.push_back(high);
 Row low{1,{},-1024LL*(49*49+4*(1023+2*153+153))};low.c.fill(-1);rows.push_back(low);
 for(int h=0;h<8;h++){
  int t=0,one=0;
  for(int a=0;a<8;a++)if(o[a]&&a!=h){int pairs=0;for(int b=0;b<8;b++)if(b<(b^h^a)&&o[b]&&o[b^h^a])pairs++;one+=d[h^a]-pairs;}
  for(int a=0;a<8;a++)if(o[a])for(int b=a+1;b<8;b++)if(o[b])for(int c=b+1;c<8;c++)if(o[c]&&(a^b^c)==h)t++;
  Row r{0,{},-1024LL*max(98+47*o[h],145*o[h]+6*(one+t))};for(int u=0;u<8;u++)r.c[u]=-ch(u,h);rows.push_back(r);
 }
 bool changed=true;I mn[2][8],mx[2][8];auto bounds=[&](int u){mn[0][u]=mn[1][u]=BIG;mx[0][u]=mx[1][u]=-BIG;for(auto [a,b]:V[u]){mn[0][u]=min(mn[0][u],a);mn[1][u]=min(mn[1][u],b);mx[0][u]=max(mx[0][u],a);mx[1][u]=max(mx[1][u],b);}};
 for(int u=0;u<8;u++)bounds(u);
 while(changed){changed=false;
  for(auto r:rows){
   I val[8],s=0;for(int u=0;u<8;u++){val[u]=r.c[u]*(r.c[u]>0?mn[r.i][u]:mx[r.i][u]);s+=val[u];}if(s>r.rhs)return false;
   for(int u=0;u<8;u++)if(r.c[u]){
    I limit=r.rhs-s+val[u];if(r.c[u]*(r.c[u]>0?mx[r.i][u]:mn[r.i][u])<=limit)continue;
    auto &vv=V[u];vv.erase(remove_if(vv.begin(),vv.end(),[&](auto x){return r.c[u]*(r.i?x.second:x.first)>limit;}),vv.end());
    if(vv.empty())return false;bounds(u);changed=true;
   }
  }
 }
 return true;
}
bool energy(vector<int> J){
 int b=J.size(),M=1024/b,D=0;for(int h:J)D+=d[h];
 int ann=0;for(int u=0;u<8;u++){bool a=true;for(int h:J)if(ch(u,h)<0){a=false;break;}if(a)ann|=1<<u;}
 I n0=49+2*D,H0=0;for(int u=0;u<8;u++)if(ann>>u&1)H0+=Hhi[u];
 I R=H0-M*n0*n0-8LL*b*M*(1176-D)+4LL*b*b*M*(M-1),sv=0;
 int seen=ann;for(int u=1;u<8;u++)if(!(seen>>u&1)){
  I n=49,H=0;for(int h:J)n+=2*ch(u,h)*d[h];
  for(int v=0;v<8;v++)if(ann>>v&1){seen|=1<<(u^v);H+=Hlo[u^v];}
  I val=H-M*n*n;if(val>R)return false;sv+=val;
 }
 return sv<=(b-1)*R;
}
void test(int D){
 nodes++;
 for(int u=0;u<8;u++){
  int n=49;for(int h=1;h<8;h++)n+=2*ch(u,h)*d[h];norms[u]=n;if(n<0||n>=200)return;
  auto x=T[u==0?0:u==4?1:2][orig[u]+8][n];if(x.lo4==BIG)return;
  Hlo[u]=x.lo4;Hhi[u]=x.hi4;L3[u]=x.lo3;U3[u]=x.hi3;
 }
 eligible++;
 if(!energy({0,1,2,3,4,5,6,7})){full++;return;}
 for(auto J:Jlist)if(!energy(J)){small++;return;}
 for(int h=0;h<8;h++){
  I upper=0;for(int u=0;u<8;u++)upper+=(ch(u,h)>0?U3[u]:-L3[u]);
  int t=0,one=0;
  for(int a=0;a<8;a++)if(o[a]&&a!=h){int pairs=0;for(int b=0;b<8;b++)if(b<(b^h^a)&&o[b]&&o[b^h^a])pairs++;one+=d[h^a]-pairs;}
  for(int a=0;a<8;a++)if(o[a])for(int b=a+1;b<8;b++)if(o[b])for(int c=b+1;c<8;c++)if(o[c]&&(a^b^c)==h)t++;
  I bound=max(98+47*o[h],145*o[h]+6*(one+t));
  if(upper<1024*bound){third++;return;}
 }
 if(!canonical())return;canon++;if(!joint()){jointfail++;return;}survive++;if(survive<=20){cout<<"pass mask="<<mask<<" d=";for(int h=1;h<8;h++)cout<<d[h]<<",";cout<<"\n";}
}
void gen(int h,int D,int cap){
 if(h==8){test(D);return;}
 int old=d[h];for(int v=max(1,old);v<=10&&D+v+7-h<=cap;v++){d[h]=v;gen(h+1,D+v,cap);}d[h]=old;
}
int main(){
 auto start=chrono::steady_clock::now();tables();for(int i=0;i<3;i++)for(int j=0;j<17;j++)for(int k=0;k<200;k++){auto &v=Dom[i][j][k];sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());}
 for(int a=1;a<4;a++)for(int b=1;b<4;b++)if(a!=b)for(int c=4;c<8;c++){
  array<int,8>g;for(int h=0;h<8;h++)g[h]=((h&1)?a:0)^((h&2)?b:0)^((h&4)?c:0);G.push_back(g);
 }assert(G.size()==24);cerr<<"tables "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"s\n";
 for(int S=1;S<256;S+=2){int z=__builtin_popcount((unsigned)S);if(z!=2&&z!=4)continue;vector<int>J;for(int h=0;h<8;h++)if(S>>h&1)J.push_back(h);bool ok=true;for(int a:J)for(int b:J)if(!(S>>(a^b)&1))ok=false;if(ok)Jlist.push_back(J);}
 for(mask=0;mask<256;mask++){
  pop=__builtin_popcount((unsigned)mask);for(int h=0;h<8;h++)o[h]=mask>>h&1;
  for(int u=0;u<8;u++){orig[u]=0;for(int h=0;h<8;h++)orig[u]+=ch(u,h)*o[h];}
  for(int h=1;h<8;h++){d[h]=0;for(int a=0;a<8;a++)if(a<(a^h))d[h]+=o[a]*o[a^h];}
  gen(1,0,15+pop);
 }
 cout<<"profiles "<<nodes<<" spectral "<<eligible<<" full "<<full<<" smaller "<<small<<" third "<<third<<" joint canonical "<<canon<<" jointfail "<<jointfail<<" remain "<<survive<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
