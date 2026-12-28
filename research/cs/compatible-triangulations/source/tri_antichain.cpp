// Exact triangulation type enumeration and inclusion-minimal set antichain.
// Uses integer geometry, maximal clique pivoting, and rooted rotation-system
// canonicalization. n<=10; filtered data triangular hull.
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using I=long long;
struct Pt{int x,y;};
I cross(Pt a,Pt b,Pt c){return I(b.x-a.x)*(c.y-a.y)-I(b.y-a.y)*(c.x-a.x);}
int n,m;vector<pair<int,int>> es;int eid[11][11];
Pt p[11];vector<int> h;U compat[55],forceMask,allMask;int rot[11][10],rpos[11][11];
uint64_t visited=0,triCount=0,keysCount=0;
set<U> cur;
constexpr int BLOCKS=64;using Bits=array<U,BLOCKS>;
struct Row {int idx,sz;Bits b;};
vector<Row> antichain;unordered_map<U,int> codeid;vector<U> rev;
int blocks=0;
set<U> universal;
vector<Pt> hullpts;
int pc(U k){return __builtin_popcountll(k);}
int low(U k){return __builtin_ctzll(k);}
void geom(){
 vector<int> o(n);iota(o.begin(),o.end(),0);sort(o.begin(),o.end(),[](int a,int b){return tie(p[a].x,p[a].y)<tie(p[b].x,p[b].y);});
 auto chain=[](vector<int> o){vector<int> H;for(int x:o){while(H.size()>=2&&cross(p[H[H.size()-2]],p[H.back()],p[x])<=0)H.pop_back();H.push_back(x);}H.pop_back();return H;};
 h=chain(o);reverse(o.begin(),o.end());auto z=chain(o);h.insert(h.end(),z.begin(),z.end());assert(h.size()==3);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)assert(cross(p[i],p[j],p[k]));
 for(int i=0;i<n;i++){
  vector<int> a;for(int j=0;j<n;j++)if(i!=j)a.push_back(j);
  auto half=[&](int j){int x=p[j].x-p[i].x,y=p[j].y-p[i].y;return y<0||(y==0&&x<0);};
  sort(a.begin(),a.end(),[&](int j,int k){if(half(j)!=half(k))return half(j)<half(k);return cross(p[i],p[j],p[k])>0;});
  for(int j=0;j<n-1;j++){rot[i][j]=a[j];rpos[i][a[j]]=j;}
 }
 forceMask=0;
 for(int i=0;i<m;i++)compat[i]=allMask^(U(1)<<i);
 for(int i=0;i<m;i++)for(int j=0;j<i;j++){
  auto[a,b]=es[i];auto[c,d]=es[j];
  if(a==c||a==d||b==c||b==d)continue;
  if((cross(p[a],p[b],p[c])>0)!=(cross(p[a],p[b],p[d])>0) &&
     (cross(p[c],p[d],p[a])>0)!=(cross(p[c],p[d],p[b])>0)){
    compat[i]^=U(1)<<j;compat[j]^=U(1)<<i;
  }
 }
 for(int i=0;i<m;i++)if(pc(compat[i])==m-1)forceMask|=U(1)<<i;
}
U key(U edges){
 int nb[11]={},deg[11]={};
 for(U k=edges;k;k&=k-1){auto[a,b]=es[low(k)];nb[a]|=1<<b;nb[b]|=1<<a;deg[a]++;deg[b]++;}
 U best=~U(0);pair<int,int> md={100,100};
 for(int i=0;i<3;i++)for(int s:{-1,1}){int a=h[i],b=h[(i+s+3)%3];md=min(md,{deg[a],deg[b]});}
 for(int i=0;i<3;i++)for(int s:{-1,1}){
  int a=h[i],b=h[(i+s+3)%3];
  if(pair<int,int>{deg[a],deg[b]}!=md)continue;
  int lab[11],queue[11],pa[11];fill(lab,lab+n,-1);int cnt=2;
  lab[a]=0;lab[b]=1;queue[0]=a;queue[1]=b;pa[a]=b;pa[b]=a;
  for(int t=0;t<cnt;t++){
   int u=queue[t],j0=rpos[u][pa[u]];
   for(int z=0;z<n-1;z++){
    int j=(j0+s*z+2*(n-1))%(n-1),v=rot[u][j];
    if((nb[u]>>v&1)&&lab[v]<0){lab[v]=cnt;queue[cnt++]=v;pa[v]=u;}
   }
  }
  assert(cnt==n);
  U code=0;for(U k=edges;k;k&=k-1){auto[x,y]=es[low(k)];code|=U(1)<<eid[lab[x]][lab[y]];}
  for(int x:h)code|=U(1)<<(m+lab[x]);best=min(best,code);
 }
 return best;
}
void bk(U R,U P,U X){
 if(!(P|X)){
  assert(pc(R)==3*n-6);triCount++;cur.insert(key(R));return;
 }
 // Pivot maximizing number of candidates adjacent in compatibility graph.
 U Q=P|X;int u=-1,bs=-1;
 for(U t=Q;t;t&=t-1){int v=low(t),a=pc(P&compat[v]);if(a>bs){bs=a;u=v;}}
 U C=P&~compat[u];
 while(C){
  int v=low(C);U b=U(1)<<v;C^=b;
  bk(R|b,P&compat[v],X&compat[v]);
  P^=b;X|=b;
 }
}
bool subset(const Bits& a,const Bits& b){for(int i=0;i<blocks;i++)if(a[i]&~b[i])return false;return true;}
bool disjoint(const Bits& a,const Bits& b){for(int i=0;i<blocks;i++)if(a[i]&b[i])return false;return true;}
int main(int argc,char**argv){
 if(argc<3)return 2;n=atoi(argv[1]);assert(n<=10&&n>=4);for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){eid[i][j]=eid[j][i]=es.size();es.push_back({i,j});}
 m=es.size();allMask=(U(1)<<m)-1;ifstream in(argv[2],ios::binary);
 int lim=argc>3?atoi(argv[3]):INT_MAX,skip=argc>4?atoi(argv[4]):0;
 if(skip)in.seekg(I(skip)*2*n*(n<=8?1:2));
 int idx=skip;set<U> total;
 auto t0=chrono::steady_clock::now();
 while(idx<lim){
  bool ok=true;
  for(int j=0;j<n;j++){
   unsigned char b[4];int nb=n<=8?2:4;
   if(!in.read((char*)b,nb)){ok=false;break;}
   p[j]=n<=8?Pt{b[0],b[1]}:Pt{b[0]+256*b[1],b[2]+256*b[3]};
  }
  if(!ok)break;
  geom();cur.clear();uint64_t before=triCount;
  bk(forceMask,allMask^forceMask,0);
  assert(cur.size());visited++;total.insert(cur.begin(),cur.end());
  Bits a{};for(U z:cur){auto it=codeid.find(z);int id;if(it==codeid.end()){id=rev.size();assert(id<BLOCKS*64);codeid[z]=id;rev.push_back(z);}else id=it->second;a[id/64]|=U(1)<<(id%64);}
  blocks=(rev.size()+63)/64;int asz=cur.size();
  if(visited==1)universal=cur;else{set<U> z;set_intersection(universal.begin(),universal.end(),cur.begin(),cur.end(),inserter(z,z.begin()));universal.swap(z);}
  bool dominated=false;
  for(auto &r:antichain){
   if(disjoint(r.b,a)){
    cout<<"DISJOINT "<<r.idx<<" "<<idx<<" types "<<r.sz<<" "<<asz<<endl;
    return 0;
   }
   if(r.sz<=asz&&subset(r.b,a)){dominated=true;break;}
  }
  if(!dominated){
   antichain.erase(remove_if(antichain.begin(),antichain.end(),[&](auto&r){return asz<=r.sz&&subset(a,r.b);}),antichain.end());
   antichain.push_back({idx,asz,a});
  }
  if(idx%1000==0)cout<<"idx "<<idx<<" visited "<<visited<<" triangulations "<<triCount<<" maps "<<total.size()<<" antichain "<<antichain.size()<<" universal "<<universal.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
  idx++;
 }
 cout<<"COMPLETE "<<visited<<" triangulations "<<triCount<<" maps "<<total.size()<<" antichain "<<antichain.size()<<" universal "<<universal.size()<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 sort(antichain.begin(),antichain.end(),[](auto&a,auto&b){return a.sz<b.sz;});
 int q=0;for(auto&r:antichain){if(q++>=80)break;cout<<"MIN "<<r.idx<<" "<<r.sz;for(int i=0;i<(int)rev.size();i++)if(r.b[i/64]>>(i%64)&1)cout<<" "<<rev[i];cout<<endl;}
 cout<<"UNIVERSAL";for(U z:universal)cout<<" "<<z;cout<<endl;
}
