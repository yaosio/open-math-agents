#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Pack{U P,Q,D;vector<int>V;int loss;};vector<Pack>packs;int T[12],B[32],slack[32],idx[32],q,k,N,h,K,m,off,gg[6],ss[6];U dt[32],ALL;long long nodes;bool caphit;const long long CAP=1000000;
int pc(U m){return __builtin_popcountll(m);}U shift(U m,int d){U r=0;for(U z=m;z;z&=z-1)r|=1ULL<<(__builtin_ctzll(z)^d);return r;}
U sum(const Pack&a,const Pack&b){U r=0;for(int x:a.V)r|=shift(b.P,x);return r;}
bool inner(){for(int d=0;d<N;d++){U M=dt[d];int un=0;for(int y=0;y<N;y++){int z=y^d;if(y>z)continue;if(idx[y]<0||idx[z]<0)un+=d?B[y]*B[z]:B[y]*(B[y]-1)/2;else M|=d?sum(packs[idx[y]],packs[idx[z]]):packs[idx[y]].D;}
 if(pc(M)+un<K)return false;}return true;}
bool crossrow(int y,int v,int p){int total=0;U M=0;int j=y==v?p:idx[y];if(j>=0){M|=packs[j].Q;total+=h*m;}for(int i=0;i<q;i++){int x=y^gg[i];int j=x==v?p:idx[x];if(j>=0){M|=shift(packs[j].P,ss[i]);total+=h;}}return total-pc(M)<=slack[y];}
bool cross(int v,int p){if(!crossrow(v,v,p))return false;for(int i=0;i<q;i++)if(!crossrow(v^gg[i],v,p))return false;return true;}
bool dfs(){
 if(++nodes>CAP){caphit=true;return false;}if(!inner())return false;
 int best=-1;vector<int>opts;
 for(int v=0;v<N;v++)if(B[v]==h&&idx[v]<0){vector<int>R;for(int j=0;j<(int)packs.size();j++)if(packs[j].loss<=slack[v]&&cross(v,j))R.push_back(j);
 if(R.empty())return false;if(best<0||R.size()<opts.size()){best=v;opts=move(R);if(opts.size()==1)break;}}
 if(best<0)return true;
 reverse(opts.begin(),opts.end());for(int j:opts){idx[best]=j;if(dfs())return true;if(caphit)return false;idx[best]=-1;}return false;
}
int main(){int id;while(cin>>id>>q>>off){k=q-1;N=1<<k;h=32/N;K=512/N;m=16-q;for(int i=0;i<m;i++)cin>>T[i];if(q!=4&&q!=5)continue;
 ALL=K==64?~0ULL:((1ULL<<K)-1);for(int i=0;i<q;i++){gg[i]=i<k?1<<i:N-1;ss[i]=i<k?0:off;}
 int r[64]={};U tm=0,D=0;for(int i=0;i<m;i++){int x=T[i];tm|=1ULL<<x;for(int j=0;j<m;j++)D|=1ULL<<(x^T[j]);for(int j=0;j<i;j++)r[x^T[j]]++;}
 fill(dt,dt+N,0);dt[0]=D;for(int i=0;i<q;i++){dt[gg[i]]|=shift(tm,ss[i]);for(int j=0;j<i;j++)dt[gg[i]^gg[j]]|=1ULL<<(ss[i]^ss[j]);}
 // Build all translated near-packs of h points, loss<=2.
 set<U>PP;if(h==2){for(int a=1;a<K;a++)if(r[a]<=1){U P=1ULL|(1ULL<<a);for(int v=0;v<K;v++)PP.insert(shift(P,v));}}
 else if(h==4){for(int a=1;a<K;a++)for(int b=a+1;b<K;b++)for(int c=b+1;c<K;c++){if(r[a]+r[b]+r[c]+r[a^b]+r[a^c]+r[b^c]>1)continue;U P=1ULL|(1ULL<<a)|(1ULL<<b)|(1ULL<<c);for(int v=0;v<K;v++)PP.insert(shift(P,v));}}
 packs.clear();for(U P:PP){Pack x{P,0,0,{},0};for(U z=P;z;z&=z-1){int v=__builtin_ctzll(z);x.V.push_back(v);x.Q|=shift(tm,v);x.D|=shift(P,v);}x.loss=h*m-pc(x.Q);if(x.loss<=2)packs.push_back(x);}
 for(int d=0;d<=q/2;d++){int e=(1<<d)-1;for(int y=0;y<N;y++){B[y]=h+(y==0)+(y==e);slack[y]=m*(B[y]-h);for(int i=0;i<q;i++)slack[y]+=((y^gg[i])==0)+((y^gg[i])==e);idx[y]=-1;}
 int root=0;while(B[root]!=h)root++;for(int y=0;y<N;y++)if(B[y]==h&&slack[y]<=slack[root])root=y;
 bool found=false;nodes=0;caphit=false;auto now=chrono::steady_clock::now();
 for(int j=0;j<(int)packs.size();j++)if((packs[j].P&1)&&packs[j].loss<=slack[root]){idx[root]=j;if(dfs()){found=true;break;}if(caphit)break;fill(idx,idx+N,-1);}
 cout<<"id "<<id<<" q "<<q<<" dist "<<d<<" packs "<<packs.size()<<" result "<<(found?"LIVE":caphit?"CAP":"NO")<<" nodes "<<nodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;}
 }}
