// Guard-independent upper bound on shortest path length for two slices.
// Compress any repeated visit to one slice SCC into a shortest path within it.
// Union-SCC DAG bounds the total weight of a simple compressed itinerary.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
U T[12],OLD[12];int N=64;
U step(U f,const array<U,12>&g,bool rev=false){U z=0;for(int i=0;i<6;i++){int k=1<<i;if(!rev)z|=((f&g[2*i])>>k)|((f&g[2*i+1])<<k);else z|=((f<<k)&g[2*i])|((f>>k)&g[2*i+1]);}return z;}
void dist(U s,const array<U,12>&g,uint8_t*d){fill(d,d+64,255);int l=0;U fr=s,seen=s;while(fr){U q=fr;while(q){int u=__builtin_ctzll(q);q&=q-1;d[u]=l;}fr=step(fr,g)&~seen;seen|=fr;l++;}}
struct S{array<U,12>g;array<uint8_t,64>cid,rep,w,ec;array<U,64>adj;int nc=0,sum=0,maxd=0;};
S build(array<U,12>g){S s{};s.g=g;int idx[64],low[64],st[64],sp=0,tm=0;fill(idx,idx+64,-1);U on=0;
 auto dfs=[&](auto&&self,int u)->void{idx[u]=low[u]=tm++;st[sp++]=u;on|=U(1)<<u;U q=step(U(1)<<u,g);
 while(q){int v=__builtin_ctzll(q);q&=q-1;if(idx[v]<0){self(self,v);low[u]=min(low[u],low[v]);}else if(on>>v&1)low[u]=min(low[u],idx[v]);}
 if(low[u]==idx[u]){U group=0;int v;do{v=st[--sp];on&=~(U(1)<<v);group|=U(1)<<v;s.cid[v]=s.nc;}while(v!=u);
 s.rep[s.nc]=u;int diam=0;U all=group;while(all){int x=__builtin_ctzll(all);all&=all-1;uint8_t d[64];dist(U(1)<<x,g,d);U p=group;while(p){int y=__builtin_ctzll(p);p&=p-1;diam=max(diam,(int)d[y]);s.ec[x]=max(s.ec[x],d[y]);}}
 s.w[s.nc]=diam+1;s.sum+=diam+1;s.maxd=max(s.maxd,diam);U out=step(group,g)&~group;while(out){int x=__builtin_ctzll(out);out&=out-1;assert(s.cid[x]<s.nc);s.adj[s.nc]|=U(1)<<s.cid[x];}
 s.nc++;
 }};for(int u=0;u<64;u++)if(idx[u]<0)dfs(dfs,u);return s;}
int bound(S const&a,S const&b,S const&u){int w[64]{},dp[64]{},best=0;for(int j=0;j<a.nc;j++)w[u.cid[a.rep[j]]]+=a.w[j];for(int j=0;j<b.nc;j++)w[u.cid[b.rep[j]]]+=b.w[j];for(int j=0;j<u.nc;j++){int t=0;U q=u.adj[j];while(q){int i=__builtin_ctzll(q);q&=q-1;t=max(t,dp[i]);}dp[j]=w[j]+t;best=max(best,dp[j]);}return best-1;}
struct Cross {vector<pair<int,int>>edge;map<U,long long> pat;map<U,vector<U>> mins;};
int GUARD_LOW[729],GUARD_REST[729],GREMS[729][6],GN[729];U GTRUTH[729];
void initguards(){for(int z=1;z<729;z++){int t=z,p=1;for(int i=0;i<6;i++){int q=t%3;t/=3;if(q){int rem=z-q*p;GREMS[z][GN[z]++]=rem;if(GN[z]==1){GUARD_LOW[z]=2*i+q-1;GUARD_REST[z]=rem;}}p*=3;}GTRUTH[z]=GTRUTH[GUARD_REST[z]]|T[GUARD_LOW[z]];}}
Cross cross(S const&a,S const&b){Cross C;int id[64][64];memset(id,-1,sizeof id);U lit[12]{};
 for(int x=0;x<64;x++){int &k=id[a.cid[x]][b.cid[x]];if(k<0){k=C.edge.size();C.edge.emplace_back(a.cid[x],a.nc+b.cid[x]);}for(int i=0;i<6;i++)lit[2*i+(x>>i&1)]|=U(1)<<k;}
 U pat[729]{};C.pat[0]++;C.mins[0].push_back(0);for(int z=1;z<729;z++){U m=pat[z]=pat[GUARD_REST[z]]|lit[GUARD_LOW[z]];C.pat[m]++;bool min=true;for(int i=0;i<GN[z];i++)if(pat[GREMS[z][i]]==m){min=false;break;}if(min)C.mins[m].push_back(GTRUTH[z]);}
 U all=C.edge.size()==64?~U(0):((U(1)<<C.edge.size())-1);C.pat[all]++;if(C.mins[all].empty())C.mins[all].push_back(~U(0));return C;}
using W=__uint128_t;
int lowbit(W q){return (uint64_t)q?__builtin_ctzll((uint64_t)q):64+__builtin_ctzll((uint64_t)(q>>64));}
int qbound(S const&a,S const&b,Cross const&c,U f,U r){int n=a.nc+b.nc;W adj[128]{},on=0;int w[128],idx[128],low[128],st[128],cid[128],dp[128]{},sp=0,tm=0,nc=0,best=0;fill(idx,idx+n,-1);
 for(int i=0;i<a.nc;i++){adj[i]=a.adj[i];w[i]=a.w[i];}for(int i=0;i<b.nc;i++){adj[a.nc+i]=W(b.adj[i])<<a.nc;w[a.nc+i]=b.w[i];}
 for(int i=0;i<(int)c.edge.size();i++){auto[x,y]=c.edge[i];if(f>>i&1)adj[x]|=W(1)<<y;if(r>>i&1)adj[y]|=W(1)<<x;}
 auto dfs=[&](auto&&self,int u)->void{idx[u]=low[u]=tm++;st[sp++]=u;on|=W(1)<<u;W q=adj[u];while(q){int v=lowbit(q);q&=q-1;if(idx[v]<0){self(self,v);low[u]=min(low[u],low[v]);}else if(on>>v&1)low[u]=min(low[u],idx[v]);}
 if(low[u]==idx[u]){int v,s=0,t=0;W out=0,group=0;do{v=st[--sp];on&=~(W(1)<<v);group|=W(1)<<v;out|=adj[v];cid[v]=nc;s+=w[v];}while(v!=u);out&=~group;while(out){int v=lowbit(out);out&=out-1;t=max(t,dp[cid[v]]);}dp[nc++]=s+t;best=max(best,s+t);}};
 for(int u=0;u<n;u++)if(idx[u]<0)dfs(dfs,u);return best-1;}
int gb(S const&a,S const&b,Cross const&c,U f,U r,U&st0,U&st1){int n=a.nc+b.nc,mat[128][128],w[128];for(int i=0;i<n;i++){w[i]=i<a.nc?a.w[i]:b.w[i-a.nc];fill(mat[i],mat[i]+n,1000);mat[i][i]=0;}for(int i=0;i<a.nc;i++){U q=a.adj[i];while(q){int j=__builtin_ctzll(q);q&=q-1;mat[i][j]=w[i];}}for(int i=0;i<b.nc;i++){U q=b.adj[i];while(q){int j=__builtin_ctzll(q);q&=q-1;mat[a.nc+i][a.nc+j]=w[a.nc+i];}}
 for(int i=0;i<(int)c.edge.size();i++){auto [x,y]=c.edge[i];if(f>>i&1)mat[x][y]=w[x];if(r>>i&1)mat[y][x]=w[y];}
 for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)mat[i][j]=min(mat[i][j],mat[i][k]+mat[k][j]);int best=0,tail[128]{};for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(mat[i][j]<1000){best=max(best,mat[i][j]+w[j]-1);if(i!=j)tail[i]=max(tail[i],mat[i][j]+w[j]-w[i]);}
 st0=st1=0;for(int x=0;x<64;x++){if(tail[a.cid[x]]+a.ec[x]>=51)st0|=U(1)<<x;if(tail[a.nc+b.cid[x]]+b.ec[x]>=51)st1|=U(1)<<x;}return best;}
int ecc(S const&a,S const&b,U f,U r,int x,int&goal){U lo=x<64?U(1)<<x:0,hi=x>=64?U(1)<<(x-64):0,sl=lo,sh=hi;int d=0;goal=x;
 while(lo||hi){U nl=(step(lo,a.g)|(hi&r))&~sl,nh=(step(hi,b.g)|(lo&f))&~sh;if(!nl&&!nh)return d;lo=nl;hi=nh;sl|=lo;sh|=hi;d++;goal=lo?__builtin_ctzll(lo):64+__builtin_ctzll(hi);}
 return d;}
string lit(int a){return string(a%2?"+":"-")+to_string(a/2+1);}
string bits(int a){string s;for(int i=0;i<7;i++)s+=char('0'+(a>>i&1));return s;}
void writeguard(ofstream&o,U m,int e){if(!m)return;if(m==~U(0)){o<<"action "<<lit(e^1)<<" "<<lit(e)<<"\n";return;}for(int z=1;z<729;z++){int t=z;U k=0;for(int i=0;i<6;i++){int q=t%3;t/=3;if(q)k|=T[2*i+q-1];}if(k==m){t=z;for(int i=0;i<6;i++){int q=t%3;t/=3;if(q)o<<"action "<<lit(2*i+q-1)<<" "<<lit(e)<<"\n";}return;}}abort();}
int main(int argc,char**argv){for(int p=0;p<12;p++)for(int u=0;u<64;u++)if((u>>(p/2)&1)==p%2)T[p]|=U(1)<<u;for(int e=0;e<12;e++)OLD[e]=T[e^1];initguards();ifstream f(argv[1]);array<U,12>base{};bool countonly=argc>2&&atoi(argv[2]);int p,e;vector<pair<int,int>>A;while(f>>p>>e){base[e]|=T[p]&OLD[e];A.push_back({p,e});}int uncond=0;for(int e=0;e<12;e++)if(base[e]==OLD[e])uncond|=1<<e;
 auto start=chrono::steady_clock::now();vector<S>V(4096);vector<int>weak;int strongmax=0;vector<int> masks;for(int m=0;m<4096;m++){if(m&uncond)continue;auto g=base;for(int e=0;e<12;e++)if(m>>e&1)g[e]=OLD[e];V[m]=build(g);masks.push_back(m);if(V[m].nc>1)weak.push_back(m);else strongmax=max(strongmax,V[m].maxd);}
 map<array<U,64>,vector<int>> reachClasses;vector<int> minimalMasks;for(int m:masks){auto &s=V[m];U comp[64]{},reach[64]{};for(int x=0;x<64;x++)comp[s.cid[x]]|=U(1)<<x;for(int j=0;j<s.nc;j++){reach[j]=comp[j];U q=s.adj[j];while(q){int k=__builtin_ctzll(q);q&=q-1;reach[j]|=reach[k];}}
 array<U,64> key;for(int x=0;x<64;x++)key[x]=reach[s.cid[x]];auto&v=reachClasses[key];bool dom=false;for(int a:v)if((a&m)==a){dom=true;break;}if(!dom){v.push_back(m);minimalMasks.push_back(m);}}
 cout<<"slice reach classes "<<reachClasses.size()<<" minimal masks "<<minimalMasks.size()<<" of "<<masks.size()<<endl;masks=move(minimalMasks);
 long long total=0,simple=0,weighted=0,pairs=0,pat=0,raw=0,patremain=0,rawremain=0,minremain=0,eval=0,starts=0;int maxcheck=0;int best=0;array<long long,128> hist{};for(int a:masks)for(int b:masks){if(a>=b)continue;
 if((V[a].nc==1&&V[a].maxd<=36)||(V[b].nc==1&&V[b].maxd<=36)||(V[a].nc==1&&V[b].nc==1))continue;
 total++;if(V[a].sum+V[b].sum<=51)simple++;int d=bound(V[a],V[b],V[a|b]);assert(d<=V[a].sum+V[b].sum-1);weighted+=(d<=50);best=max(best,d);hist[d]++;if(d>=51){auto c=cross(V[a],V[b]);bool any=false;for(auto [f,fn]:c.pat)for(auto [r,rn]:c.pat){pat++;raw+=fn*rn;U st0,st1;if(qbound(V[a],V[b],c,f,r)>=51&&gb(V[a],V[b],c,f,r,st0,st1)>=51&&(st0||st1)){any=true;patremain++;rawremain+=fn*rn;minremain+=c.mins[f].size()*c.mins[r].size();
 for(U fm:c.mins[f])for(U rm:c.mins[r]){eval++;if(countonly){starts+=__builtin_popcountll(st0)+__builtin_popcountll(st1);continue;}for(int x=0;x<128;x++){if(x<64?!(st0>>x&1):!(st1>>(x-64)&1))continue;int y;int q=ecc(V[a],V[b],fm,rm,x,y);starts++;maxcheck=max(maxcheck,q);if(q>=51){cout<<"FOUND "<<q<<" slice masks "<<a<<" "<<b<<" start "<<x<<" goal "<<y<<endl;ofstream o("answer-slice-scc.txt");o<<"vars 7\n";for(auto [p,e]:A)o<<"action "<<lit(p)<<" "<<lit(e)<<"\n";for(int e=0;e<12;e++){if(a>>e&1)o<<"action -7 "<<lit(e)<<"\n";if(b>>e&1)o<<"action +7 "<<lit(e)<<"\n";}writeguard(o,fm,13);writeguard(o,rm,12);o<<"start "<<bits(x)<<"\ngoal "<<bits(y)<<"\n";return 0;}}}}}pairs+=any;}}
 cout<<"strong max "<<strongmax<<" residual unordered slice pairs "<<total<<" sum cut "<<simple<<" union DAG cut "<<weighted<<" remaining after SCC bound "<<total-weighted<<" remaining unordered slice pairs "<<pairs<<" quotient guard patterns "<<pat<<" surviving "<<patremain<<" raw guards "<<raw<<" surviving "<<rawremain<<" minimal guard pairs "<<minremain<<" evaluated minimal graphs "<<eval<<" starts "<<starts<<" max checked "<<maxcheck<<" max bound "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;cout<<(countonly?"COUNT only, not a proof":"EXACT no51 for every pivot guard and all endpoints")<<endl;
}
