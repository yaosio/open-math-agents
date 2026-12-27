#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Pack{U P,Q,D;vector<int>V;int loss;};vector<Pack>packs;int T[13],B[8],slack[8],idx[8];U dt[8];int N=8;long long nodes;bool caphit;const long long CAP=2000000;
int pc(U m){return __builtin_popcountll(m);}U shift(U m,int d){U r=0;for(U z=m;z;z&=z-1)r|=1ULL<<(__builtin_ctzll(z)^d);return r;}
U sum(const Pack&a,const Pack&b){U r=0;for(int x:a.V)r|=shift(b.P,x);return r;}
bool inner(){for(int d=0;d<8;d++){U M=dt[d];int un=0;for(int y=0;y<8;y++){int z=y^d;if(y>z)continue;if(idx[y]<0||idx[z]<0)un+=d?B[y]*B[z]:B[y]*(B[y]-1)/2;else M|=d?sum(packs[idx[y]],packs[idx[z]]):packs[idx[y]].D;}
 if(pc(M)+un<64)return false;}return true;}
bool cross(int v,int p){ // compute local redundancy in cells affected by assigning v
 for(int y:{v,v^1,v^2,v^4}){int total=0;U M=0;for(int x:{y,y^1,y^2,y^4}){int k=x==v?p:idx[x];if(k<0)continue;if(x==y){M|=packs[k].Q;total+=52;}else{M|=packs[k].P;total+=4;}}
 if(total-pc(M)>slack[y])return false;}return true;}
bool dfs(){
 if(++nodes>CAP){caphit=true;return false;}if(!inner())return false;
 int best=-1;vector<int>opts;
 for(int v=0;v<8;v++)if(B[v]==4&&idx[v]<0){vector<int>R;for(int k=0;k<(int)packs.size();k++)if(packs[k].loss<=slack[v]&&cross(v,k))R.push_back(k);
 if(R.empty())return false;if(best<0||R.size()<opts.size()){best=v;opts=move(R);if(opts.size()==1)break;}}
 if(best<0)return true;
 reverse(opts.begin(),opts.end());for(int k:opts){idx[best]=k;if(dfs())return true;if(caphit)return false;idx[best]=-1;}return false;
}
int main(){int id,d;while(cin>>id>>d){for(int &x:T)cin>>x;int r[64]={};U tm=0,D=0;for(int x:T){tm|=1ULL<<x;for(int y:T)D|=1ULL<<(x^y);}for(int i=0;i<13;i++)for(int j=0;j<i;j++)r[T[i]^T[j]]++;
 int e=(1<<d)-1;for(int y=0;y<8;y++){B[y]=4+(y==0)+(y==e);slack[y]=13*(B[y]-4);for(int i=0;i<3;i++)slack[y]+=( (y^(1<<i))==0 )+( (y^(1<<i))==e );idx[y]=-1;}
 int ml=0;for(int y=0;y<8;y++)if(B[y]==4)ml=max(ml,slack[y]);
 // Enumerate translation classes of exact/near pack and all translated copies once.
 set<U>PP;for(int a=1;a<64;a++)for(int b=a+1;b<64;b++)for(int c=b+1;c<64;c++){
 int loss=r[a]+r[b]+r[c]+r[a^b]+r[a^c]+r[b^c];if(2*loss>ml)continue;U P=1ULL|(1ULL<<a)|(1ULL<<b)|(1ULL<<c);for(int v=0;v<64;v++)PP.insert(shift(P,v));}
 packs.clear();for(U P:PP){Pack x{P,0,0,{},0};for(U z=P;z;z&=z-1){int v=__builtin_ctzll(z);x.V.push_back(v);x.Q|=shift(tm,v);x.D|=shift(P,v);}x.loss=52-pc(x.Q);if(x.loss<=ml)packs.push_back(x);}
 for(int q=0;q<8;q++)dt[q]=q==0?D:__builtin_popcount(q)==1?tm:__builtin_popcount(q)==2?1ULL:0;
 int root=0;while(B[root]!=4)root++;for(int y=0;y<8;y++)if(B[y]==4&&slack[y]<slack[root])root=y;
 bool found=false;nodes=0;caphit=false;auto now=chrono::steady_clock::now();
 for(int k=0;k<(int)packs.size();k++)if((packs[k].P&1)&&packs[k].loss<=slack[root]){idx[root]=k;if(dfs()){found=true;break;}if(caphit)break;fill(idx,idx+8,-1);}
 cout<<"id "<<id<<" dist "<<d<<" packs "<<packs.size()<<" result "<<(found?"LIVE":caphit?"CAP":"NO")<<" nodes "<<nodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 if(found){for(int y=0;y<8;y++)if(idx[y]>=0)cout<<y<<":"<<packs[idx[y]].P<<" ";cout<<endl;}
 }}
