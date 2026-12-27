#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Pack{U P,Q,D;vector<int>V;int loss;array<U,4>prof{};};vector<Pack>packs;int T[12],B[32],slack[32],idx[32],q,k,N,h,K,m,off,gg[6],ss[6];U dt[32],ALL;long long nodes;bool caphit;const long long CAP=1000000;
int pc(U m){return __builtin_popcountll(m);}U shift(U a,int v){if(v&1)a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);if(v&2)a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);if(v&4)a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);if(v&8)a=((a&0x00ff00ff00ff00ffULL)<<8)|((a>>8)&0x00ff00ff00ff00ffULL);if(v&16)a=((a&0x0000ffff0000ffffULL)<<16)|((a>>16)&0x0000ffff0000ffffULL);if(v&32)a=(a<<32)|(a>>32);return a;}
U sum(const Pack&a,const Pack&b){U r=0;for(int x:a.V)r|=shift(b.P,x);return r;}
bool inner(){for(int d=0;d<N;d++){U M=dt[d];int un=0;for(int y=0;y<N;y++){int z=y^d;if(y>z)continue;if(idx[y]<0||idx[z]<0)un+=d?B[y]*B[z]:B[y]*(B[y]-1)/2;else M|=d?sum(packs[idx[y]],packs[idx[z]]):packs[idx[y]].D;}
 if(pc(M)+un<K)return false;}return true;}
bool crossrow(int y,int v,int p){int total=0;U M=0;int j=y==v?p:idx[y];if(j>=0){M|=packs[j].Q;total+=h*m;}for(int i=0;i<q;i++){int x=y^gg[i];int j=x==v?p:idx[x];if(j>=0){M|=shift(packs[j].P,ss[i]);total+=h;}}return total-pc(M)<=slack[y];}
bool cross(int v,int p){for(int y=0;y<N;y++)if(idx[y]>=0&&__builtin_parity(y^v)==0){int l=0;for(int i=0;i<4;i++)l+=pc(packs[p].prof[i]^packs[idx[y]].prof[i]);if(l>slack[y]+slack[v])return false;}if(!crossrow(v,v,p))return false;for(int i=0;i<q;i++)if(!crossrow(v^gg[i],v,p))return false;return true;}
bool compat(int y,int j,int z,int l){
 const Pack&A=packs[j],&B=packs[l];
 if(__builtin_parity(y^z)==0){int n=0;for(int k=0;k<4;k++)n+=pc(A.prof[k]^B.prof[k]);if(n>slack[y]+slack[z])return false;}
 for(int t=0;t<N;t++){
  U M=0,Q=0;int loss=0;
  if(t==y){M=A.Q;loss+=A.loss;}else for(int i=0;i<q;i++)if((t^y)==gg[i]){M=shift(A.P,ss[i]);break;}
  if(t==z){Q=B.Q;loss+=B.loss;}else for(int i=0;i<q;i++)if((t^z)==gg[i]){Q=shift(B.P,ss[i]);break;}
  if(M&&Q&&loss+pc(M&Q)>slack[t])return false;
 }
 return true;
}
bool dfs(vector<vector<int>> const&D){
 if(++nodes>CAP){caphit=true;return false;}if(!inner())return false;
 int best=-1;for(int v=0;v<N;v++)if(B[v]==h&&idx[v]<0){if(D[v].empty())return false;if(best<0||D[v].size()<D[best].size())best=v;}
 if(best<0)return true;
 auto order=D[best];reverse(order.begin(),order.end());for(int j:order){
  if(!cross(best,j))continue;idx[best]=j;
  if(!inner()){idx[best]=-1;continue;}
  auto Q=D;bool ok=true;for(int v=0;v<N;v++)if(B[v]==h&&idx[v]<0&&v!=best){
   auto&X=Q[v];X.erase(remove_if(X.begin(),X.end(),[&](int l){return !compat(best,j,v,l);}),X.end());if(X.empty()){ok=false;break;}
  }
  if(ok&&dfs(Q))return true;if(caphit)return false;idx[best]=-1;
 }return false;
}
int main(){int id,sep;while(cin>>id>>q>>off>>sep){k=q-1;N=1<<k;h=32/N;K=512/N;m=16-q;for(int i=0;i<m;i++)cin>>T[i];if(q!=4&&q!=5)continue;
 ALL=K==64?~0ULL:((1ULL<<K)-1);for(int i=0;i<q;i++){gg[i]=i<k?1<<i:N-1;ss[i]=i<k?0:off;}
 int r[64]={};U tm=0,D=0;for(int i=0;i<m;i++){int x=T[i];tm|=1ULL<<x;for(int j=0;j<m;j++)D|=1ULL<<(x^T[j]);for(int j=0;j<i;j++)r[x^T[j]]++;}
 fill(dt,dt+N,0);dt[0]=D;for(int i=0;i<q;i++){dt[gg[i]]|=shift(tm,ss[i]);for(int j=0;j<i;j++)dt[gg[i]^gg[j]]|=1ULL<<(ss[i]^ss[j]);}
 // Build all translated near-packs of h points, loss<=2.
 set<U>PP;if(h==2){for(int a=1;a<K;a++)if(r[a]<=1){U P=1ULL|(1ULL<<a);for(int v=0;v<K;v++)PP.insert(shift(P,v));}}
 else if(h==4){for(int a=1;a<K;a++)for(int b=a+1;b<K;b++)for(int c=b+1;c<K;c++){if(r[a]+r[b]+r[c]+r[a^b]+r[a^c]+r[b^c]>1)continue;U P=1ULL|(1ULL<<a)|(1ULL<<b)|(1ULL<<c);for(int v=0;v<K;v++)PP.insert(shift(P,v));}}
 packs.clear();for(U P:PP){Pack x{P,0,0,{},0};for(U z=P;z;z&=z-1){int v=__builtin_ctzll(z);x.V.push_back(v);x.Q|=shift(tm,v);x.D|=shift(P,v);}x.loss=h*m-pc(x.Q);if(x.loss<=2){int cc[64]={};for(int v:x.V)for(int j=0;j<m;j++){int u=v^T[j];if(off){int b=31-__builtin_clz(off);if(u>>b&1)u^=off;u=((u>>(b+1))<<b)|(u&((1<<b)-1));}cc[u]++;}for(int i=0;i<K;i++){assert(cc[i]<=4);for(int j=0;j<cc[i];j++)x.prof[j]|=1ULL<<i;}packs.push_back(x);}}
 for(int d=sep;d<=sep;d++){int e=(1<<d)-1;for(int y=0;y<N;y++){B[y]=h+(y==0)+(y==e);slack[y]=m*(B[y]-h);for(int i=0;i<q;i++)slack[y]+=((y^gg[i])==0)+((y^gg[i])==e);idx[y]=-1;}
 int root=0;while(B[root]!=h)root++;for(int y=0;y<N;y++)if(B[y]==h&&slack[y]<=slack[root])root=y;
 bool found=false;nodes=0;caphit=false;auto now=chrono::steady_clock::now();
 for(int j=0;j<(int)packs.size();j++)if((packs[j].P&1)&&packs[j].loss<=slack[root]){bool canon=true;for(int x:packs[j].V)if(shift(packs[j].P,x)<packs[j].P)canon=false;if(!canon)continue;idx[root]=j;vector<vector<int>>D(N);bool rootok=true;for(int v=0;v<N;v++)if(B[v]==h&&v!=root){for(int l=0;l<(int)packs.size();l++)if(packs[l].loss<=slack[v]&&compat(root,j,v,l))D[v].push_back(l);if(D[v].empty())rootok=false;}if(rootok&&dfs(D)){found=true;break;}if(caphit)break;fill(idx,idx+N,-1);}
 cout<<"id "<<id<<" q "<<q<<" dist "<<d<<" packs "<<packs.size()<<" result "<<(found?"LIVE":caphit?"CAP":"NO")<<" nodes "<<nodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;}
 }}
