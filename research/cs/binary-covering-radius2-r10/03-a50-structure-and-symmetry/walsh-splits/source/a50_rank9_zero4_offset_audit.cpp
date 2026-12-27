#include<bits/stdc++.h>
using namespace std;using U=uint32_t;const U ALL=~0u;
struct Pair{int a,b,d;U P,Q;};vector<Pair>pairs;vector<int>L;int T[12],idx[16],deg0,deg1;bool good[16],active[16];long long nodes;bool caphit;const long long CAP=3000000;
U ts[16];int budget[16]; 
U sum(Pair a,Pair b){return (1u<<(a.a^b.a))|(1u<<(a.a^b.b))|(1u<<(a.b^b.a))|(1u<<(a.b^b.b));}
bool inner(){for(int d=1;d<16;d++){U M=ts[d];int un=0;for(int y=0;y<16;y++){int z=y^d;if(y>z)continue;if(idx[y]<0||idx[z]<0)un++;else M|=sum(pairs[idx[y]],pairs[idx[z]]);}
 if(__builtin_popcount(M)+4*un+budget[d]<32)return false;}return true;}
bool local(int v,U&free){if(idx[v]<0)return true;U m=pairs[idx[v]].Q;if(__builtin_popcount(m)!=24)return false;
 for(int i=0;i<4;i++){int w=v^(1<<i);if(idx[w]<0)continue;U p=pairs[idx[w]].P;if(m&p)return false;m|=p;}free=~m;return true;}
bool dfs(){
 if(++nodes>CAP){caphit=true;return false;}
 if(!inner())return false;
 U free[16];for(int v=0;v<16;v++)if(good[v]&&idx[v]>=0&&!local(v,free[v]))return false;
 int best=-1;vector<int>opts;
 for(int v=0;v<16;v++)if(active[v]&&idx[v]<0){U F=ALL,nb=0;
  for(int i=0;i<4;i++){int w=v^(1<<i);if(good[w]&&idx[w]>=0)F&=free[w];if(good[v]&&idx[w]>=0){if(nb&pairs[idx[w]].P)return false;nb|=pairs[idx[w]].P;}}
  vector<int>R;
  if(good[v]){for(int k:L)if(!(pairs[k].P&~F)&&!(pairs[k].Q&nb))R.push_back(k);}
  else for(int k=0;k<(int)pairs.size();k++)if(!(pairs[k].P&~F))R.push_back(k);
  if(R.empty())return false;
  if(best<0||R.size()<opts.size()){best=v;opts=move(R);if(opts.size()==1)break;}
 }
 if(best<0)return true;
 reverse(opts.begin(),opts.end());for(int k:opts){idx[best]=k;if(dfs())return true;if(caphit)return false;idx[best]=-1;}return false;
}
int main(){int id,d;while(cin>>id>>d){for(int &x:T)cin>>x;pairs.clear();L.clear();U tm=0;for(int x:T)tm|=1u<<x;
 for(int a=0;a<32;a++)for(int b=a+1;b<32;b++){U Q=0;for(int x:T)Q|=1u<<(x^a),Q|=1u<<(x^b);Pair p{a,b,a^b,(1u<<a)|(1u<<b),Q};if(__builtin_popcount(Q)==24)L.push_back(pairs.size());pairs.push_back(p);}
 int e=(1<<d)-1;for(int y=0;y<16;y++){good[y]=__builtin_popcount(y)>1&&__builtin_popcount(y^e)>1;active[y]=false;idx[y]=-1;}
 for(int y=0;y<16;y++)if(good[y]){active[y]=true;for(int i=0;i<4;i++)active[y^(1<<i)]=true;}
 for(int q=1;q<16;q++){int w=__builtin_popcount(q);ts[q]=w==1?tm:(w==2?1u:0u);budget[q]=4+(d>0&&q==e);}
 int root=find(good,good+16,true)-good;bool found=false;nodes=0;caphit=false;auto now=chrono::steady_clock::now();
 for(int k:L)if(pairs[k].a==0){idx[root]=k;if(dfs()){found=true;break;}if(caphit)break;fill(idx,idx+16,-1);}
 cout<<"id "<<id<<" dist "<<d<<" result "<<(found?"LIVE":caphit?"CAP":"NO")<<" nodes "<<nodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 if(found){for(int y=0;y<16;y++)if(idx[y]>=0)cout<<y<<":"<<pairs[idx[y]].a<<","<<pairs[idx[y]].b<<" ";cout<<endl;}
 }}
