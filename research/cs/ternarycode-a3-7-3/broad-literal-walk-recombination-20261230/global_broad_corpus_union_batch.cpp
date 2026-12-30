// Degree reductions mutate one graph copy in-place. Copy graph only
// for actual branch alternatives, not on hundreds of thousands of folds.
// Reconstruct a witness by undoing reductions in reverse order.
#include<bits/stdc++.h>
using namespace std;constexpr int M=256;using Bits=bitset<M>;
struct Graph{array<Bits,M> a;Bits alive;};
int N,sec;uint64_t nodes=0,iso=0,leaf=0,tri=0,folds=0,dom=0,cover=0,simp=0,twins=0,tfold=0,ntcalls=0,ntprune=0,ntzero=0,ntone=0;auto start=chrono::steady_clock::now();bool extended=false,ntmode=false;
int first(const Bits&b){return b.any()?int(b._Find_first()):-1;}
int maxdegree(const Graph&G,Bits P){int best=-1,bd=-1;for(size_t i=P._Find_first();i<M;i=P._Find_next(i)){int d=(G.a[i]&P).count();if(d>bd)bd=d,best=i;}return best;}
int cliquecover(const Graph&G){Bits P=G.alive;int k=0;while(P.any()){++k;Bits Q=P;while(Q.any()){int v=maxdegree(G,Q);P.reset(v);Q&=G.a[v];}}return k;}
// Nemhauser-Trotter half-integral vertex cover reduction via a
// bipartite double cover. Minimum double vertex cover gives x_v in
// {0,1/2,1}; V0 can be included in a maximum independent set, V1 excluded.
int nt(const Graph&G,Bits&zero,Bits&one){
 ++ntcalls;int mate[M],im[M];fill(mate,mate+M,-1);fill(im,im+M,-1);vector<int>order;
 for(size_t i=G.alive._Find_first();i<M;i=G.alive._Find_next(i))order.push_back(i);
 sort(order.begin(),order.end(),[&](int a,int b){return (G.a[a]&G.alive).count()<(G.a[b]&G.alive).count();});
 auto aug=[&](auto&&self,int u,Bits&seen)->bool{Bits q=(G.a[u]&G.alive)&~seen;for(size_t v=q._Find_first();v<M;v=q._Find_next(v)){if(seen[v])continue;seen.set(v);if(mate[v]<0||self(self,mate[v],seen)){mate[v]=u;im[u]=v;return true;}}return false;};
 int matches=0;for(int u:order){Bits seen;if(aug(aug,u,seen))matches++;}
 Bits L,R,Q;for(int u:order)if(im[u]<0)L.set(u),Q.set(u);
 while(Q.any()){int u=first(Q);Q.reset(u);Bits z=(G.a[u]&G.alive)&~R;if(im[u]>=0)z.reset(im[u]);
  for(size_t v=z._Find_first();v<M;v=z._Find_next(v)){R.set(v);assert(mate[v]>=0);if(!L[mate[v]])L.set(mate[v]),Q.set(mate[v]);}}
 zero=L&~R&G.alive;one=R&~L&G.alive;
 // Each x0 vertex can only have x1 neighbors (LP feasibility).
 for(size_t u=zero._Find_first();u<M;u=zero._Find_next(u))assert(((G.a[u]&G.alive)&~one).none());
 return int(G.alive.count())-(matches+1)/2;
}
struct Red{int type,v,u,w,x,y;};
void undo(vector<Red>&R,vector<int>&S){for(auto it=R.rbegin();it!=R.rend();++it){auto a=*it;
 if(a.type==1)S.push_back(a.v);
 else if(a.type==2){auto p=find(S.begin(),S.end(),a.v);if(p==S.end())S.push_back(a.v);else{*p=a.u;S.push_back(a.w);}}
 else if(a.type==3){S.push_back(a.v);S.push_back(a.u);}
 else if(a.type==4){auto p=find(S.begin(),S.end(),a.v);if(p==S.end()){S.push_back(a.v);S.push_back(a.u);}else{*p=a.w;S.push_back(a.x);S.push_back(a.y);}}
}}
bool solve(Graph G,int need,vector<int>&S){
 vector<Red>R;
 while(true){
  if((++nodes&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec)throw 1;
  if(need<=0){undo(R,S);return true;}if(int(G.alive.count())<need)return false;
  bool reduced=false;
  for(size_t v=G.alive._Find_first();v<M;v=G.alive._Find_next(v)){
   Bits q=G.a[v]&G.alive;int d=q.count();
   if(d<=1){if(!d)++iso;else ++leaf;G.alive&=~q;G.alive.reset(v);R.push_back({1,int(v),0,0,0,0});need--;reduced=true;break;}
   if(d==2){int u=first(q);q.reset(u);int w=first(q);
    if(G.a[u][w]){++tri;G.alive.reset(v);G.alive.reset(u);G.alive.reset(w);R.push_back({1,int(v),0,0,0,0});need--;reduced=true;break;}
    ++folds;Bits z=(G.a[u]|G.a[w])&G.alive;z.reset(v);z.reset(u);z.reset(w);G.alive.reset(u);G.alive.reset(w);
    for(size_t j=G.alive._Find_first();j<M;j=G.alive._Find_next(j))G.a[j].set(v,z[j]);G.a[v]=z;
    R.push_back({2,int(v),u,w,0,0});need--;reduced=true;break;
   }
  }
  if(reduced)continue;
  if(extended){
   for(size_t v=G.alive._Find_first();v<M;v=G.alive._Find_next(v)){
    Bits q=G.a[v]&G.alive;if(q.count()>12)continue;bool complete=true;
    for(size_t u=q._Find_first();u<M;u=q._Find_next(u)){Bits other=q;other.reset(u);if((other&~G.a[u]).any()){complete=false;break;}}
    if(complete){++simp;G.alive&=~q;G.alive.reset(v);R.push_back({1,int(v),0,0,0,0});need--;reduced=true;break;}
   }
   if(reduced)continue;
   for(size_t v=G.alive._Find_first();v<M&&!reduced;v=G.alive._Find_next(v)){
    Bits q=G.a[v]&G.alive;if(q.count()!=3)continue;
    for(size_t u=G.alive._Find_next(v);u<M;u=G.alive._Find_next(u))if((G.a[u]&G.alive)==q){
     vector<int>z;for(size_t j=q._Find_first();j<M;j=q._Find_next(j))z.push_back(j);
     bool independent=!G.a[z[0]][z[1]]&&!G.a[z[0]][z[2]]&&!G.a[z[1]][z[2]];
     if(!independent){++twins;G.alive&=~q;G.alive.reset(v);G.alive.reset(u);R.push_back({3,int(v),int(u),0,0,0});need-=2;reduced=true;break;}
     ++tfold;Bits b=(G.a[z[0]]|G.a[z[1]]|G.a[z[2]])&G.alive;b&=~q;b.reset(v);b.reset(u);G.alive&=~q;G.alive.reset(u);
     for(size_t j=G.alive._Find_first();j<M;j=G.alive._Find_next(j))G.a[j].set(v,b[j]);G.a[v]=b;R.push_back({4,int(v),int(u),z[0],z[1],z[2]});need-=2;reduced=true;break;
    }
   }
   if(reduced)continue;
  }
  for(size_t u=G.alive._Find_first();u<M&&!reduced;u=G.alive._Find_next(u)){
   Bits a=G.a[u]&G.alive;a.set(u);
   for(size_t v=a._Find_first();v<M;v=a._Find_next(v))if(u!=v){Bits b=G.a[v]&G.alive;b.set(v);if((a&~b).none()){++dom;G.alive.reset(v);reduced=true;break;}}
  }
  if(reduced)continue;
  if(ntmode&&need>int(G.alive.count())/2){
   Bits zero,one;int ub=nt(G,zero,one);if(ub<need){++ntprune;return false;}
   if(zero.any()||one.any()){
    ntzero+=zero.count();ntone+=one.count();
    for(size_t v=zero._Find_first();v<M;v=zero._Find_next(v))R.push_back({1,int(v),0,0,0,0});
    need-=zero.count();G.alive&=~(zero|one);continue;
   }
  }
  break;
 }
 if(cliquecover(G)<need){++cover;return false;}
 int v=maxdegree(G,G.alive);
 Graph H=G;H.alive&=~G.a[v];H.alive.reset(v);
 if(solve(H,need-1,S)){S.push_back(v);undo(R,S);return true;}
 G.alive.reset(v);if(solve(G,need,S)){undo(R,S);return true;}return false;
}

int main(int ac,char**av){sec=atoi(av[1]);int totalSec=atoi(av[2]);int max=atoi(av[3]);int target=100;extended=true;ntmode=true;int m;cin>>m;auto t0=chrono::steady_clock::now();long long sum=0,caps=0,exhausted=0;int i;
 auto hd=[](int x,int y){int z=0;for(int j=0;j<7;j++)z+=x%3!=y%3,x/=3,y/=3;return z;};
 for(i=0;i<min(m,max);i++){
  if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>totalSec)break;
  cin>>N;assert(N<=M);vector<int>W(N);for(int&x:W)cin>>x;
  Graph G;for(int j=0;j<N;j++){G.alive.set(j);for(int k=0;k<j;k++)if(hd(W[j],W[k])<3)G.a[j].set(k),G.a[k].set(j);}
  nodes=iso=leaf=tri=folds=dom=cover=simp=twins=tfold=ntcalls=ntprune=ntzero=ntone=0;start=chrono::steady_clock::now();
  vector<int>S;try{bool ok=solve(G,target,S);if(ok){assert(S.size()>=size_t(target));S.resize(target);vector<int>V;for(int v:S)V.push_back(W[v]);assert(set<int>(V.begin(),V.end()).size()==100);for(int a:V)for(int b:V)if(a!=b)assert(hd(a,b)>=3);ofstream o("/tmp/a373-broad-corpus-union-ANSWER.txt");for(int w:V){array<int,7>z;for(int k=6;k>=0;k--)z[k]=w%3,w/=3;for(int k:z)o<<k;o<<endl;}cout<<"ACTUAL100 VERIFIED pool "<<i<<endl;return 0;}exhausted++;}
  catch(int){caps++;cout<<"CAP pool "<<i<<" N "<<N<<" nodes "<<nodes<<endl;}
  sum+=nodes;if(i%100==99)cout<<"checked "<<i+1<<" exhausted "<<exhausted<<" cap "<<caps<<" nodes "<<sum<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
 }
 cout<<"END checked "<<i<<" total "<<m<<" exhausted "<<exhausted<<" caps "<<caps<<" nodes "<<sum<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t0).count()<<endl;
}
