// S34 r7 branch, E^2=98 equality; X7 Sidon forces rank5/6.
#include <bits/stdc++.h>
using namespace std;
int n,w,B[16],X[16],Y[16],T[16],sgn[16][16],typ[16][6],nt[16],g;
long long bn=0,bpass=0,yt=0,pass=0;map<tuple<int,int,int>,long long> result;
int cap=50000000;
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
set<pair<int,int>> refinements(const R&b,const R&t){
 auto B=halves(b),T=halves(t);
 vector<RR> BT,TT;vector<int> TG;
 for(auto [_,a]:B){RR r;for(int i=0;i<16;i++)r[i]=wal(a,i);BT.push_back(r);}
 for(auto [_,a]:T){RR r;for(int i=0;i<16;i++)r[i]=wal(a,i);TT.push_back(r);int g=0;for(int i=0;i<16;i++)if(a[i]%2)g^=i;TG.push_back(g);}
 set<pair<int,int>> rows;
 for(int i=0;i<(int)B.size();i++)for(int j=0;j<(int)T.size();j++){
  if(rows.count({B[i].first,T[j].first}))continue;
  bool good=true;
  for(int k=8;k<16;k++){
   int x=BT[i][k],y=TT[j][k],yn=__builtin_parity(TG[j]&k)?-y:y;
   if(abs(x)+abs(y)>13||abs(x*y)>46||(x*x-4*((x&3)==2))*(yn-3)*(yn+1)!=0){good=false;break;}
  }
  if(!good)continue;
  for(int k=0;k<16;k++){int r=0;for(int a=0;a<16;a++)r+=B[i].second[a]*T[j].second[a^k];if(r<32+(k==0?21:k==8?6:0)){good=false;break;}}
  if(good)rows.insert({B[i].first,T[j].first});
 }
 return rows;
}
bool stopped=false;
void genY(int i){
 if(stopped)return;
 if(i==n){
  ++yt;if(yt>cap){stopped=true;return;}
  for(int j=0;j<n;++j){int s=31;for(int k=1;k<n;++k)s+=sgn[j][k]*Y[k];if(s<0||s%n)return;T[j]=s/n;}
  if(T[0]<7)return;
  int centroid=0;for(int j=0;j<n;++j)if(T[j]%2)centroid^=j;if(centroid!=g)return;
  int r0=0;
  for(int j=0;j<n;++j)r0+=B[j]*T[j];
  if(r0<512/n+27||r0>512/n+46||B[0]*T[0]>r0)return;
  for(int j=1;j<n;++j){int r=0;for(int k=0;k<n;++k)r+=B[k]*T[k^j];if(r<512/n)return;}
  if(n==8)record();pass++;result[{B[0],T[0],r0-512/n}]++;return;
 }
 for(int j=0;j<nt[i];j++){Y[i]=typ[i][j];genY(i+1);}
}
void genB(int i,int r){
 if(stopped)return;
 if(i==n-1){
  B[i]+=r;bn++;
  bool good=true;
  for(int j=1;j<n;++j){int s=0;for(int k=0;k<n;++k)s+=sgn[j][k]*B[k];if(s==0||abs(s)>12){good=false;break;}X[j]=s;}
  if(good){
   bpass++;
   for(g=0;g<n&&!stopped;g++){
    bool ok=true;
    for(int j=1;j<n;++j){
     nt[j]=0;
     int x=X[j];
     for(int y=-13+abs(x);y<=13-abs(x);y++){
      if(x*y<8||x*y>46)continue;
      int yn=y*sgn[g][j];if((yn&3)!=3)continue;
      if((x*x-4*((x&3)==2))*(yn-3)*(yn+1)!=0)continue;
      typ[j][nt[j]++]=y;
     }
     if(!nt[j]){ok=false;break;}
    }
    if(ok)genY(1);
   }
  }
  B[i]-=r;return;
 }
 for(int j=0;j<=r&&!stopped;j++){B[i]+=j;genB(i+1,r-j);B[i]-=j;}
}
int main(){
 initgroup();for(int d:{6}){
  n=1<<(9-d);bn=bpass=yt=pass=0;result.clear();stopped=false;fill(B,B+16,0);
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)sgn[i][j]=__builtin_parity(i&j)?-1:1;
  for(int i=1;i<n;i*=2)B[i]=1;
  auto now=chrono::steady_clock::now();
  for(B[0]=7;B[0]<=18-(9-d)&&!stopped;++B[0])genB(1,18-B[0]-(9-d));
  cout<<d<<" B "<<bn<<" Bpass "<<bpass<<" Y "<<yt<<" valid "<<pass<<" stopped "<<stopped<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
  cout<<"ROOTS "<<roots.size()<<endl;
  for(auto [b,t]:roots){
   auto rows=refinements(b,t);set<pair<int,int>> sums={{0,0}};
   for(int i=0;i<7;i++){set<pair<int,int>> next;for(auto [a,c]:sums)for(auto [u,v]:rows)next.insert({a+u,c+v});sums=next;}
   int p=b[0]-7,q=t[0]-7;bool good=false;
   for(auto [a,c]:sums)if(3*p<=a&&a<=7*p&&(a-p)%2==0&&3*q<=c&&c<=7*q&&(c-q)%2==0)good=true;
   cout<<"ROOT ";for(int x:b)cout<<x<<",";cout<<" / ";for(int x:t)cout<<x<<",";cout<<" rows ";for(auto [a,c]:rows)cout<<a<<":"<<c<<" ";cout<<" good "<<good<<endl;
  }
  for(auto [k,v]:result){auto [b,t,e]=k;cout<<b<<" "<<t<<" "<<e<<" "<<v<<"\n";}
 }
}
