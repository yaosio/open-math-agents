// Exact algebraic compression of 3-colorability in a selected tail graph.
// An edge's color difference is ±1 in F3. Triangles impose signed DSU
// equalities. Fundamental cycles give an F3 linear system in components.
// Proper 3-coloring iff that system has a nowhere-zero vector.
#include<bits/stdc++.h>
#include "triangle_potential_core.hpp"
using namespace std;constexpr int N=729,MAXV=100,MAXE=1024;using B=bitset<MAXE>;using Vb=bitset<MAXV>;
struct DSU{int p[MAXE],s[MAXE];DSU(){for(int i=0;i<MAXE;i++)p[i]=i,s[i]=1;}pair<int,int> root(int i){if(p[i]==i)return{i,1};auto [r,t]=root(p[i]);s[i]*=t;p[i]=r;return{r,s[i]};}bool join(int a,int b,int rel){auto [x,sx]=root(a);auto [y,sy]=root(b);if(x==y)return sx==rel*sy;p[x]=y;s[x]=rel*sy*sx;return true;}};
struct Row{B p,m;int get(int i)const{return p[i]?1:m[i]?-1:0;}void addunit(int i,int s){if(s==1){if(p[i])p.reset(i),m.set(i);else if(m[i])m.reset(i);else p.set(i);}else{if(m[i])m.reset(i),p.set(i);else if(p[i])p.reset(i);else m.set(i);}}void neg(){swap(p,m);}void add(const Row&b){B z=~(p|m),w=~(b.p|b.m),np=(p&w)|(z&b.p)|(m&b.m),nm=(m&w)|(z&b.m)|(p&b.p);p=np;m=nm;}void sub(const Row&r){Row z=r;z.neg();add(z);}int first()const{return (p|m)._Find_first();}};
struct Result{int status=0,edges=0,triangles=0,components=0,rank=0,free=0;long long nodes=0;array<int,MAXV>colors{};}; // status -1 signed contradiction,-2 forced zero,-3 exhaustive no vector,0 cap,1 coloring
int D[N][N],F[N][6],T[2187][7];vector<int>ball[N];long long cap;
Result solveFlux(const vector<int>&W){Result r;int n=W.size();Vb adj[MAXV];int E[MAXV][MAXV]={};vector<pair<int,int>>es;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(D[W[i]][W[j]]==2){E[i][j]=es.size()+1;E[j][i]=-E[i][j];adj[i].set(j);adj[j].set(i);es.emplace_back(i,j);}r.edges=es.size();assert(r.edges<MAXE);
 DSU S;for(int i=0;i<n;i++)for(int j=adj[i]._Find_next(i);j<n;j=adj[i]._Find_next(j)){Vb q=adj[i]&adj[j];for(int k=q._Find_next(j);k<n;k=q._Find_next(k)){r.triangles++;if(!S.join(E[i][j]-1,E[j][k]-1,1)||!S.join(E[i][j]-1,E[i][k]-1,-1)){r.status=-1;return r;}}}
 int ids[MAXE];fill(ids,ids+MAXE,-1);vector<pair<int,int>>comp;for(int i=0;i<r.edges;i++){auto [x,s]=S.root(i);if(ids[x]<0)ids[x]=r.components++;comp.emplace_back(ids[x],s);}
 auto term=[&](int i,int j){int e=E[i][j];assert(e);auto [c,s]=comp[abs(e)-1];return pair(c,s*(e>0?1:-1));};
 vector<Row>pot(n);int par[MAXV];fill(par,par+MAXV,-2);for(int i=0;i<n;i++)if(par[i]==-2){par[i]=-1;deque<int>q={i};while(!q.empty()){int u=q.front();q.pop_front();for(int j=adj[u]._Find_first();j<n;j=adj[u]._Find_next(j))if(par[j]==-2){par[j]=u;pot[j]=pot[u];auto [c,s]=term(u,j);pot[j].addunit(c,s);q.push_back(j);}}}
 vector<Row>basis(r.components);vector<bool>have(r.components);
 for(auto [i,j]:es)if(par[i]!=j&&par[j]!=i){Row q=pot[i];auto [c,s]=term(i,j);q.addunit(c,s);q.sub(pot[j]);for(int k=q.first();k<r.components;k=q.first()){if(have[k]){if(q.get(k)==1)q.sub(basis[k]);else q.add(basis[k]);}else{if(q.get(k)==-1)q.neg();basis[k]=q;have[k]=true;r.rank++;break;}}}
 r.free=r.components-r.rank;
 for(int i=r.components-1;i>=0;i--)if(have[i]){for(int j=0;j<i;j++)if(have[j]){int v=basis[j].get(i);if(v==1)basis[j].sub(basis[i]);else if(v==-1)basis[j].add(basis[i]);}if((basis[i].p|basis[i].m).count()==1){r.status=-2;return r;}}
 // Free components appear in pivot equations; search only those that
 // actually occur there. Components unconstrained by pivots may be +1.
 vector<int>vars,vals(r.components,1);vector<vector<pair<int,int>>>users(r.components);vector<int>cnt(r.components),sum(r.components),piv;
 for(int j=0;j<r.components;j++)if(have[j]){piv.push_back(j);B q=basis[j].p|basis[j].m;q.reset(j);for(int k=q._Find_first();k<r.components;k=q._Find_next(k)){assert(!have[k]);users[k].emplace_back(j,basis[j].get(k));cnt[j]++;}}
 for(int j=0;j<r.components;j++)if(!have[j]&&!users[j].empty())vars.push_back(j);
 sort(vars.begin(),vars.end(),[&](int a,int b){return users[a].size()>users[b].size();});bool capped=false;
 function<bool(int)>search=[&](int l){if(++r.nodes>cap){capped=true;return false;}if(l==(int)vars.size())return true;int j=vars[l];for(int v:{1,-1}){bool ok=true;for(auto [a,s]:users[j]){cnt[a]--;sum[a]+=s*v;if(!cnt[a]&&sum[a]%3==0)ok=false;}vals[j]=v;if(ok&&search(l+1))return true;for(auto[a,s]:users[j]){cnt[a]++;sum[a]-=s*v;}if(capped)return false;}return false;};
 if(!search(0)){r.status=capped?0:-3;return r;}
 for(int i:piv){int t=0;B q=basis[i].p|basis[i].m;q.reset(i);for(int j=q._Find_first();j<r.components;j=q._Find_next(j))t+=basis[i].get(j)*vals[j];assert(t%3!=0);vals[i]=((t%3+3)%3==1)?-1:1;}
 for(int i=0;i<n;i++){int x=0;B q=pot[i].p|pot[i].m;for(int j=q._Find_first();j<r.components;j=q._Find_next(j))x+=pot[i].get(j)*vals[j];r.colors[i]=(x%3+3)%3;}
 for(auto [i,j]:es)assert(r.colors[i]!=r.colors[j]);r.status=1;return r;
}
void initFlux(){for(int i=0;i<N;i++){int q=i;for(int j=5;j>=0;j--)F[i][j]=q%3,q/=3;}for(int i=0;i<N;i++)for(int j=0;j<N;j++){int d=0;for(int k=0;k<6;k++)d+=F[i][k]!=F[j][k];D[i][j]=d;if(d<=1)ball[i].push_back(j);}for(int w=0;w<2187;w++){int q=w,z[7];for(int j=6;j>=0;j--)z[j]=q%3,q/=3;for(int j=0;j<7;j++){int x=0;for(int k=0;k<7;k++)if(j!=k)x=3*x+z[k];T[w][j]=x;}}}
#ifndef FLUX_LIB
int main(int argc,char**argv){cap=atoll(argv[1]);int lim=atoi(argv[2]);initFlux();int nP;cin>>nP;vector<array<int,99>>Ps(nP);for(auto&A:Ps)for(int&w:A)cin>>w;unordered_set<bitset<N>>seen;long long cores=0,sumcore=0;int maxcore=0,mincore=100;long long dsu=0,zero=0,neg=0,unknown=0,pos=0,base=0,basenodes=0,basefree=0,maxfree=0,tests=0;auto st=chrono::steady_clock::now();
 for(auto&A:Ps)for(int j=0;j<7;j++){bitset<N>K;vector<int>W;int cnt[N]={};for(int w:A){int x=T[w][j];assert(!K[x]);K.set(x);W.push_back(x);for(int z:ball[x])cnt[z]++;}if(!seen.insert(K).second)continue;if(lim>0&&(int)seen.size()>lim)goto done;
 auto br=solveFlux(W);assert(br.status==1);base++;basenodes+=br.nodes;basefree+=br.free;maxfree=max(maxfree,(long long)br.free);
 for(int x=0;x<N;x++)if(!cnt[x]){bool ok=true;for(int z:ball[x])if(cnt[z]>=3){ok=false;break;}if(!ok)continue;W.push_back(x);auto r=solveFlux(W);array<bitset<MAXV>,MAXV>ad;for(int i=0;i<100;i++)for(int j=0;j<i;j++)if(D[W[i]][W[j]]==2)ad[i].set(j),ad[j].set(i);auto co=triangleForcedCore(ad,100);assert(co.any()==(r.status==-1||r.status==-2));if(co.any()){vector<int>Q;for(int i=co._Find_first();i<100;i=co._Find_next(i))Q.push_back(W[i]);auto z=solveFlux(Q);assert(z.status<0);cores++;sumcore+=Q.size();maxcore=max(maxcore,(int)Q.size());mincore=min(mincore,(int)Q.size());}W.pop_back();tests++;if(r.status==-1)dsu++;else if(r.status==-2)zero++;else if(r.status==-3)neg++;else if(r.status==0)unknown++;else{pos++;cout<<"UNEXPECTED positive on addition"<<endl;W.push_back(x);ofstream out("/tmp/a373-ANSWER.txt");for(int i=0;i<100;i++){for(int v:F[W[i]])out<<v;out<<r.colors[i]<<"\n";}return 0;}}
 if(base%1000==0)cout<<"base "<<base<<" add "<<tests<<" dsu "<<dsu<<" zero "<<zero<<" neg "<<neg<<" unknown "<<unknown<<" positive "<<pos<<" baseFreeAvg "<<(double)basefree/base<<" maxfree "<<maxfree<<" cores "<<cores<<" avgcore "<<(double)sumcore/max(1LL,cores)<<" maxcore "<<maxcore<<" mincore "<<mincore<<" basenodes "<<basenodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
 }
 done:cout<<"END base "<<base<<" add "<<tests<<" dsu "<<dsu<<" zero "<<zero<<" neg "<<neg<<" unknown "<<unknown<<" positive "<<pos<<" baseFreeAvg "<<(double)basefree/base<<" maxfree "<<maxfree<<" cores "<<cores<<" avgcore "<<(double)sumcore/max(1LL,cores)<<" maxcore "<<maxcore<<" mincore "<<mincore<<" basenodes "<<basenodes<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
#endif
