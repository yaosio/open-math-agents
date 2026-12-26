#include <bits/stdc++.h>
using namespace std;
using U=uint32_t;
int T;U leave0[27];vector<U>seed;int deg0[27],owner[27][27];long long binom[32][11];
struct Cand{U w,b;};unordered_map<U,vector<Cand>>cands;vector<uint16_t>nc;
long long rankmask(U x){long long r=0;int i=1;while(x){int p=__builtin_ctz(x);x&=x-1;r+=binom[p][i++];}return r;}
vector<int> avail;
void sup(U x,int d,int start,int cnt){if(!d){int y=rankmask(x);nc[y]=min((int)nc[y]+cnt,65535);return;}for(int i=start;i<=int(avail.size())-d;i++)sup(x|(1u<<avail[i]),d-1,i+1,cnt);}
bool compat(U a,U b){return __builtin_popcount(a&b)<=1;}
long long nodes=0,stage[8]={};vector<Cand>A,chosen,sol;int cap[27],used[27],touch[31];U R;
bool capacity(const vector<int>&v,int left,int lost=0){
 int occ[27]={},obs[31]={};U neighbors[27]={};
 for(int i:v){for(U x=A[i].w;x;x&=x-1){int q=__builtin_ctz(x);occ[q]++;neighbors[q]|=A[i].w^(1u<<q);}for(U x=A[i].b;x;x&=x-1)obs[__builtin_ctz(x)]++;}
 int deficit=0,room=0;
 for(int a=0;a<27;a++){int c=cap[a]-used[a];assert(c>=0);int u=min(occ[a],__builtin_popcount(neighbors[a])/4);deficit+=max(0,c-u);room+=min(c,u);}
 if(deficit>2-lost||room<5*left)return false;
 for(U x=R;x;x&=x-1){int p=__builtin_ctz(x);if(touch[p]+obs[p]<2)return false;}
 return true;
}
bool dfs(vector<int>v,int left,int lost=0){
 ++nodes;if(!left){for(U x=R;x;x&=x-1)if(touch[__builtin_ctz(x)]<2)return false;sol=chosen;return true;}
 if((int)v.size()<left||!capacity(v,left,lost))return false;
 int occ[27]={};
 for(int i:v)for(U x=A[i].w;x;x&=x-1)++occ[__builtin_ctz(x)];
 int a=-1;double best=1e9;
 for(int q=0;q<27;q++)if(cap[q]>used[q]){
  int c=cap[q]-used[q],need=max(1,c-(2-lost));
  double score=double(occ[q])/need;
  // Prefer mandatory vertices on ties.
  if(c<=2-lost)score+=0.1;
  if(score<best){a=q;best=score;}
 }
 assert(a>=0);
 U bit=1u<<a;vector<int>option,other;
 for(int i:v)(A[i].w&bit?option:other).push_back(i);
 // First selected block through chosen vertex, or deliberately leave
 // all remaining capacity at that vertex as part of the two deficits.
 for(int k=0;k<(int)option.size();k++){
  int i=option[k];auto q=A[i];bool ok=true;
  for(U x=q.w;x;x&=x-1)if(used[__builtin_ctz(x)]>=cap[__builtin_ctz(x)])ok=false;
  if(!ok)continue;
  for(U x=q.w;x;x&=x-1)used[__builtin_ctz(x)]++;
  for(U x=q.b;x;x&=x-1)touch[__builtin_ctz(x)]++;
  U full=0;for(U x=q.w;x;x&=x-1){int p=__builtin_ctz(x);if(used[p]==cap[p])full|=1u<<p;}
  vector<int>w;for(int h:other)if(!(A[h].w&full)&&compat(q.w,A[h].w))w.push_back(h);
  for(int z=k+1;z<(int)option.size();z++){int h=option[z];if(!(A[h].w&full)&&compat(q.w,A[h].w))w.push_back(h);}
  chosen.push_back(q);if(dfs(move(w),left-1,lost))return true;chosen.pop_back();
  for(U x=q.w;x;x&=x-1)used[__builtin_ctz(x)]--;
  for(U x=q.b;x;x&=x-1)touch[__builtin_ctz(x)]--;
 }
 int c=cap[a]-used[a];if(lost+c<=2){
  cap[a]-=c;bool ok=dfs(move(other),left,lost+c);cap[a]+=c;if(ok)return true;
 }
 return false;
}
bool examine(U r){
 // Iterated 5-clique edge-core: each valid addition is a K5, whose
 // ten edges survive removal of any edge lacking 3 common neighbors.
 U adj[27];copy(leave0,leave0+27,adj);
 for(U x=r;x;x&=x-1){
  U B=seed[__builtin_ctz(x)];
  for(U y=B;y;y&=y-1){int a=__builtin_ctz(y);adj[a]|=B^(1u<<a);}
 }
 int C[27];for(int a=0;a<27;a++)C[a]=(__builtin_popcount(adj[a])-2)/4;
 bool changed=true;while(changed){changed=false;int loss=0;
  for(int a=0;a<27;a++){
   for(U z=adj[a]&(~0u<<(a+1));z;z&=z-1){
    int b=__builtin_ctz(z);
    if(__builtin_popcount(adj[a]&adj[b])<3){adj[a]^=1u<<b;adj[b]^=1u<<a;changed=true;}
   }
   loss+=max(0,C[a]-__builtin_popcount(adj[a])/4);
   if(loss>2)return false;
  }
 }
 ++stage[5];
 R=r;A.clear();for(U x=r;x;x=(x-1)&r)if(auto it=cands.find(x);it!=cands.end())A.insert(A.end(),it->second.begin(),it->second.end());
 assert(A.size()>=size_t(T+1));
 ++stage[1];for(int a=0;a<27;a++)cap[a]=6-deg0[a];fill(used,used+27,0);fill(touch,touch+31,0);
 for(U x=r;x;x&=x-1)for(U y=seed[__builtin_ctz(x)];y;y&=y-1)++cap[__builtin_ctz(y)];
 vector<int>v(A.size());iota(v.begin(),v.end(),0);
 if(!capacity(v,T+1))return false;
 ++stage[2];
 // Remove candidates with fewer than T compatible neighbors, iteratively.
 bool change=true;while(change){change=false;vector<int>w;
  for(int i:v){int c=0;for(int j:v)if(i!=j&&compat(A[i].w,A[j].w))if(++c>=T)break;if(c>=T)w.push_back(i);else change=true;}
  v=move(w);if((int)v.size()<T+1)return false;
 }
 ++stage[3];if(!capacity(v,T+1))return false;
 ++stage[4];
 vector<pair<int,int>> order;for(int i:v){int c=0;for(int j:v)if(i!=j&&compat(A[i].w,A[j].w))++c;order.emplace_back(c,i);}sort(order.rbegin(),order.rend());for(size_t t=0;t<v.size();t++)v[t]=order[t].second;
 return dfs(move(v),T+1);
}
int main(int argc,char**argv){T=atoi(argv[1]);assert(T>=1&&T<=9);int B[5];
 memset(owner,-1,sizeof owner);for(int i=0;i<31;i++){U x=0;for(int&a:B){cin>>a;x|=1u<<a;++deg0[a];}seed.push_back(x);for(int a:B)for(int b:B)if(a!=b){assert(owner[a][b]<0);owner[a][b]=i;}}
 for(int i=0;i<32;i++){binom[i][0]=1;for(int j=1;j<=10&&j<=i;j++)binom[i][j]=i==j?1:binom[i-1][j]+binom[i-1][j-1];}
 for(U w=31;w<1u<<27;){U m=0;int P[5],l=0;for(U x=w;x;x&=x-1)P[l++]=__builtin_ctz(x);
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if(owner[P[i]][P[j]]>=0)m|=1u<<owner[P[i]][P[j]];
  if(find(seed.begin(),seed.end(),w)==seed.end()&&__builtin_popcount(m)<=T)cands[m].push_back({w,m});
  U c=w&-w,u=w+c;w=(((u^w)>>2)/c)|u;
 }
 for(int a=0;a<27;a++)for(int b=0;b<27;b++)if(a!=b&&owner[a][b]<0)leave0[a]|=1u<<b;
 assert(!cands.count(0));nc.resize(binom[31][T]);
 auto start=chrono::steady_clock::now();
 for(auto&[m,L]:cands){avail.clear();for(int i=0;i<31;i++)if(!(m>>i&1))avail.push_back(i);sup(m,T-__builtin_popcount(m),0,L.size());}
 cerr<<"superset accumulation sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" masks "<<cands.size()<<endl;
 for(U r=(1u<<T)-1;r<1u<<31;){++stage[0];if(nc[rankmask(r)]>=T+1&&examine(r)){cout<<"FOUND "<<T<<" R="<<r<<endl;for(int i=0;i<31;i++)if(!(r>>i&1))cout<<seed[i]<<" ";for(auto a:sol)cout<<a.w<<" ";cout<<endl;return 0;}
  U c=r&-r,u=r+c;r=(((u^r)>>2)/c)|u;
 }
 cout<<"EXACT NO INCLUSION-MINIMAL TRADE "<<T<<" counts ";for(int i=0;i<=5;i++)cout<<stage[i]<<" ";cout<<"nodes "<<nodes<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
