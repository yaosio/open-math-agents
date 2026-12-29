// Exhaustively seek 100-words with >=K full 3-word subgroup orbits, by
// enumerating K-group cliques then testing any compatible remaining words.
// K=32 needs four additions; no restriction on which residual groups.
#include<bits/stdc++.h>
using namespace std;using W=__uint128_t;using U=uint64_t;W adj[108],all;int K,extra,F[2187][7],G[108][3];uint64_t nodes,leaves,cap;bool stopped;vector<int>path,answer;
int low(W q){U a=q;return a?__builtin_ctzll(a):64+__builtin_ctzll(U(q>>64));}int pc(W q){return __builtin_popcountll(U(q))+__builtin_popcountll(U(q>>64));}
int hd(int a,int b){int d=0;for(int j=0;j<7;j++)d+=F[a][j]!=F[b][j];return d;}
bool ext(vector<int>&v,int k,int start,vector<int>&chosen){if(!k)return true;if((int)v.size()-start<k)return false;for(int i=start;i<=(int)v.size()-k;i++){bool ok=true;for(int a:chosen)if(hd(a,v[i])<3){ok=false;break;}if(ok){chosen.push_back(v[i]);if(ext(v,k-1,i+1,chosen))return true;chosen.pop_back();}}return false;}
bool leaf(){leaves++;vector<int>base;for(int i:path)for(int a:G[i])base.push_back(a);vector<int>v,chosen;for(int i=0;i<108;i++)for(int a:G[i]){bool ok=true;for(int b:base)if(hd(a,b)<3){ok=false;break;}if(ok)v.push_back(a);}if((int)v.size()<extra)return false;if(ext(v,extra,0,chosen)){answer=base;answer.insert(answer.end(),chosen.begin(),chosen.end());return true;}return false;}
bool dfs(W q){if(++nodes>cap){stopped=true;return false;}if((int)path.size()==K)return leaf();if(pc(q)+(int)path.size()<K)return false;
 int V[108],C[108],n=0,col=0;
 while(q){col++;W r=q;while(r){int i=low(r);W b=W(1)<<i;r&=~b;q&=~b;r&=~adj[i];V[n]=i;C[n++]=col;}}
 W p=0;for(int i=0;i<n;i++)p|=W(1)<<V[i];
 for(int j=n-1;j>=0;j--){if(C[j]+(int)path.size()<K)return false;int i=V[j];W b=W(1)<<i;path.push_back(i);if(dfs(p&adj[i]))return true;path.pop_back();if(stopped)return false;p&=~b;}
 return false;}
int main(int argc,char**argv){K=atoi(argv[2]);extra=100-3*K;cap=stoull(argv[3]);assert(extra>=1);for(int i=0;i<2187;i++){int q=i;for(int j=6;j>=0;j--)F[i][j]=q%3,q/=3;}ifstream in(argv[1]);int id,ns=0,ncap=0;auto t=chrono::steady_clock::now();all=(W(1)<<108)-1;
 while(in>>id){for(int i=0;i<108;i++)for(int j=0;j<3;j++)in>>G[i][j];for(int i=0;i<108;i++){adj[i]=0;for(int j=0;j<108;j++)if(i!=j){bool ok=true;for(int a:G[i])for(int b:G[j])if(hd(a,b)<3)ok=false;if(ok)adj[i]|=W(1)<<j;}}
 int sg[4],anchor[4];for(int i=0;i<4;i++){in>>sg[i];anchor[i]=-1;for(int a=0;a<108;a++)for(int w:G[a])if(w==sg[i])anchor[i]=a;assert(anchor[i]>=0);}nodes=leaves=0;stopped=false;path.clear();bool ok=false;for(int a:anchor){path={a};if(dfs(adj[a])){ok=true;break;}if(stopped)break;}cout<<id<<" "<<(ok?10:stopped?0:20)<<" nodes "<<nodes<<" leaves "<<leaves<<endl;if(ok){assert(answer.size()==100);for(int i=0;i<100;i++)for(int j=0;j<i;j++)assert(hd(answer[i],answer[j])>=3);ofstream out("/tmp/a373-ANSWER.txt");for(int a:answer){for(int b:F[a])out<<b;out<<"\n";}return 0;}ns+=!stopped;ncap+=stopped;}
 cerr<<"exact excluded "<<ns<<" capped "<<ncap<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
