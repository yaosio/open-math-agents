#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,2>;
void sb(M&m,int x){m[x>>6]|=1ULL<<(x&63);}bool get(M m,int x){return m[x>>6]>>(x&63)&1;}int pc(M m){return __builtin_popcountll(m[0])+__builtin_popcountll(m[1]);}M inter(M a,M b){return {a[0]&b[0],a[1]&b[1]};}M un(M a,M b){return {a[0]|b[0],a[1]|b[1]};}int first(M m){return m[0]?__builtin_ctzll(m[0]):64+__builtin_ctzll(m[1]);}void rm(M&m,int x){m[x>>6]&=~(1ULL<<(x&63));}
U perm(U a,int v){if(v&1)a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);if(v&2)a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);if(v&4)a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);if(v&8)a=((a&0x00ff00ff00ff00ffULL)<<8)|((a>>8)&0x00ff00ff00ff00ffULL);if(v&16)a=((a&0x0000ffff0000ffffULL)<<16)|((a>>16)&0x0000ffff0000ffffULL);if(v&32)a=(a<<32)|(a>>32);return a;}
M sh(M a,int v){return {perm(a[v>>6],v&63),perm(a[(v>>6)^1],v&63)};}
vector<int>elts(M a){vector<int>R;for(int i=0;i<2;i++)for(U z=a[i];z;z&=z-1)R.push_back(64*i+__builtin_ctzll(z));return R;}
M TM[128],adj[3][128];U parity[128];int pro[128],d1,d2;vector<int>H,rep;
long long nodes,leaves,parpass,compass;bool caphit;const long long CAP=2000000;set<M>out;
int mincost(M C){int z=0;for(int x:rep){int c=0,n=0;for(int j=0;j<(int)H.size();j++)if(get(C,x^H[j])){c|=1<<j;n++;}
 if(!n)continue;if(H.size()==2||n==1){z++;continue;}
 if(n>=3){z+=2;continue;}int a=__builtin_ctz(c),b=__builtin_ctz(c&(c-1));int d=H[a]^H[b];z+=d==d1||d==d2?1:2;
 }return z;}
M canon(M P){M m=P;for(int x:elts(P))m=min(m,sh(P,x));return m;}
void dfs(M C,M cov,M P,U par,int n,int slack){
 if(++nodes>CAP){caphit=true;return;}if(!n){leaves++;if(__builtin_popcountll(par)>4)return;parpass++;M hole{~cov[0],~cov[1]};if(mincost(hole)>18)return;compass++;out.insert(canon(P));return;}
 if(pc(C)<n)return;while(pc(C)>=n){int x=first(C);rm(C,x);int loss=pc(inter(cov,TM[x]));if(loss>slack)continue;M B=P;sb(B,x);
  M L=inter(C,adj[(slack-loss)/2][x]);dfs(L,un(cov,TM[x]),B,par^parity[x],n-1,slack-loss);if(caphit)return;
 }}
int main(int argc,char**argv){int cap=argc>1?atoi(argv[1]):999999;unordered_set<int>live;{ifstream f("a50-rank9-two-pair-screen.log");string l;while(getline(f,l)){istringstream in(l);int id,np,a,b,c,d;string s;in>>id>>s>>np>>s>>a>>b>>c>>d;if(in&&d)live.insert(id);}}
 ifstream in("a50-rank9-pairblock-shapes.in");int id,n1,total=0;long long work=0;int closed=0,caps=0;auto now=chrono::steady_clock::now();while(in>>id>>n1>>d1>>d2){vector<int>T(14-n1);for(int&x:T)in>>x;if(n1!=2||!live.count(id))continue;
 H={0,d1};if(d2!=d1){H.push_back(d2);H.push_back(d1^d2);}map<int,int>ix;rep.clear();int N=0;for(int x=0;x<128;x++){int a=127;for(int y:H)a=min(a,x^y);if(!ix.count(a)){ix[a]=N++;rep.push_back(a);}pro[x]=ix[a];}
 int r[128]={};for(int i=0;i<12;i++)for(int j=0;j<i;j++)r[T[i]^T[j]]++;
 for(int x=0;x<128;x++){TM[x]={};parity[x]=0;for(int y:T){sb(TM[x],x^y);parity[x]^=1ULL<<pro[x^y];}
  for(int k=0;k<3;k++){adj[k][x]={};for(int y=0;y<128;y++)if(x!=y&&r[x^y]<=k)sb(adj[k][x],y);}}
 nodes=leaves=parpass=compass=0;caphit=false;out.clear();M P{1,0};dfs(adj[2][0],TM[0],P,parity[0],7,4);work+=nodes;
 if(caphit)caps++;else if(out.empty())closed++;
 cout<<id<<" "<<(caphit?"CAP":out.empty()?"NO":"LIVE")<<" sets "<<out.size()<<" nodes "<<nodes<<" leaves "<<leaves<<" parity "<<parpass<<" complement "<<compass<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 if(++total>=cap)break;
 }
 cerr<<"total "<<total<<" closed "<<closed<<" cap "<<caps<<" nodes "<<work<<endl;
}
