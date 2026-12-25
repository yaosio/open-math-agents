// Guard-independent upper bound on shortest path length for two slices.
// Compress any repeated visit to one slice SCC into a shortest path within it.
// Union-SCC DAG bounds the total weight of a simple compressed itinerary.
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
U T[12],OLD[12];int N=64;
U step(U f,const array<U,12>&g,bool rev=false){U z=0;for(int i=0;i<6;i++){int k=1<<i;if(!rev)z|=((f&g[2*i])>>k)|((f&g[2*i+1])<<k);else z|=((f<<k)&g[2*i])|((f>>k)&g[2*i+1]);}return z;}
void dist(U s,const array<U,12>&g,uint8_t*d){fill(d,d+64,255);int l=0;U fr=s,seen=s;while(fr){U q=fr;while(q){int u=__builtin_ctzll(q);q&=q-1;d[u]=l;}fr=step(fr,g)&~seen;seen|=fr;l++;}}
struct S{array<U,12>g;array<uint8_t,64>cid,rep,w;array<U,64>adj;int nc=0,sum=0,maxd=0;};
S build(array<U,12>g){S s{};s.g=g;int idx[64],low[64],st[64],sp=0,tm=0;fill(idx,idx+64,-1);U on=0;
 auto dfs=[&](auto&&self,int u)->void{idx[u]=low[u]=tm++;st[sp++]=u;on|=U(1)<<u;U q=step(U(1)<<u,g);
 while(q){int v=__builtin_ctzll(q);q&=q-1;if(idx[v]<0){self(self,v);low[u]=min(low[u],low[v]);}else if(on>>v&1)low[u]=min(low[u],idx[v]);}
 if(low[u]==idx[u]){U group=0;int v;do{v=st[--sp];on&=~(U(1)<<v);group|=U(1)<<v;s.cid[v]=s.nc;}while(v!=u);
 s.rep[s.nc]=u;int diam=0;U all=group;while(all){int x=__builtin_ctzll(all);all&=all-1;uint8_t d[64];dist(U(1)<<x,g,d);U p=group;while(p){int y=__builtin_ctzll(p);p&=p-1;diam=max(diam,(int)d[y]);}}
 s.w[s.nc]=diam+1;s.sum+=diam+1;s.maxd=max(s.maxd,diam);U out=step(group,g)&~group;while(out){int x=__builtin_ctzll(out);out&=out-1;assert(s.cid[x]<s.nc);s.adj[s.nc]|=U(1)<<s.cid[x];}
 s.nc++;
 }};for(int u=0;u<64;u++)if(idx[u]<0)dfs(dfs,u);return s;}
int bound(S const&a,S const&b,S const&u){int w[64]{},dp[64]{},best=0;for(int j=0;j<a.nc;j++)w[u.cid[a.rep[j]]]+=a.w[j];for(int j=0;j<b.nc;j++)w[u.cid[b.rep[j]]]+=b.w[j];for(int j=0;j<u.nc;j++){int t=0;U q=u.adj[j];while(q){int i=__builtin_ctzll(q);q&=q-1;t=max(t,dp[i]);}dp[j]=w[j]+t;best=max(best,dp[j]);}return best-1;}
long long quotient_patterns(S const&a,S const&b,int &ncross){int id[64][64];memset(id,-1,sizeof id);U lit[12]{};ncross=0;
 for(int x=0;x<64;x++){int &k=id[a.cid[x]][b.cid[x]];if(k<0)k=ncross++;for(int i=0;i<6;i++)lit[2*i+(x>>i&1)]|=U(1)<<k;}
 vector<U> vals{0};unordered_set<U> seen{0};for(U l:lit){size_t n=vals.size();for(size_t j=0;j<n;j++)if(seen.insert(vals[j]|l).second)vals.push_back(vals[j]|l);}
 return vals.size();}
int main(int argc,char**argv){for(int p=0;p<12;p++)for(int u=0;u<64;u++)if((u>>(p/2)&1)==p%2)T[p]|=U(1)<<u;for(int e=0;e<12;e++)OLD[e]=T[e^1];ifstream f(argv[1]);array<U,12>base{};int p,e;while(f>>p>>e)base[e]|=T[p]&OLD[e];int uncond=0;for(int e=0;e<12;e++)if(base[e]==OLD[e])uncond|=1<<e;
 auto start=chrono::steady_clock::now();vector<S>V(4096);vector<int>weak;int strongmax=0;for(int m=0;m<4096;m++){if(m&uncond)continue;auto g=base;for(int e=0;e<12;e++)if(m>>e&1)g[e]=OLD[e];V[m]=build(g);if(V[m].nc>1)weak.push_back(m);else strongmax=max(strongmax,V[m].maxd);}
 long long total=0,simple=0,weighted=0,pattern_pairs=0,raw_pairs=0;int pattern_max=0,cross_max=0;int best=0;array<long long,128> hist{};for(int a:weak)for(int b:weak){if((a&b)==a||(a&b)==b)continue;total++;if(V[a].sum+V[b].sum<=51)simple++;int d=bound(V[a],V[b],V[a|b]);assert(d<=V[a].sum+V[b].sum-1);weighted+=(d<=50);best=max(best,d);hist[d]++;if(d>=51&&a<b){int ncross;long long z=quotient_patterns(V[a],V[b],ncross);pattern_pairs+=z*z;raw_pairs+=730LL*730;pattern_max=max(pattern_max,(int)z);cross_max=max(cross_max,ncross);}}
 cout<<"strong max "<<strongmax<<" residual incomparable "<<total<<" sum cut "<<simple<<" union DAG cut "<<weighted<<" remain "<<total-weighted<<" unordered residual raw guard pairs "<<raw_pairs<<" quotient guard pairs "<<pattern_pairs<<" max patterns "<<pattern_max<<" max cross edges "<<cross_max<<" max bound "<<best<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;for(int d=0;d<128;d++)if(hist[d])cout<<d<<" "<<hist[d]<<endl;
}
