// Reconstruct each 35-word joint link and bound every remaining point's incidence by
// the exact maximum clique among candidate words through that point (or a time-limited
// safe upper bound). Sum residual degrees must be 175; any lower upper bound refutes.
#include <bits/stdc++.h>
using namespace std;using u=uint16_t;using U=__uint128_t;using W=uint64_t;constexpr int NW=69,NC=4368;int pp[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};struct Flag{int type;vector<u>rows;};vector<Flag>F;vector<u>C;array<W,NW> blocks[65536],base[100];int pc(u v){return __builtin_popcount(v);}int pc128(U a){return __builtin_popcountll((W)a)+__builtin_popcountll((W)(a>>64));}int low(U a){W z=a;return z?__builtin_ctzll(z):64+__builtin_ctzll((W)(a>>64));}u move(u b,uint32_t m){u res=0;while(b){int i=__builtin_ctz(b);b&=b-1;if(i==15)res|=1<<15;else{int a=(m>>(5*(i/3)))&31;res|=1u<<(3*(a/6)+pp[a%6][i%3]);}}return res;}
struct MC{vector<U>a;int best=0,goal,n;long long nodes=0,lim;bool abort=false;vector<int> id,stack,bestpath;
void search(U P,int d){if(abort||best>=goal)return;if(++nodes>lim){abort=true;return;}if(d>best){best=d;bestpath=stack;}if(d+pc128(P)<=best)return;int order[128],bounds[128],k=0,c=0;U X=P;while(X){c++;U Q=X;while(Q){int v=low(Q);U b=U(1)<<v;Q&=~b;X&=~b;Q&=~a[v];order[k]=v;bounds[k++]=c;}}while(k){--k;if(d+bounds[k]<=best||abort||best>=goal)return;int v=order[k];stack.push_back(v);search(P&a[v],d+1);stack.pop_back();P&=~(U(1)<<v);}}
int solve(vector<u>v,int target,long long cap){n=v.size();goal=target;lim=cap;if(n>128)return target;vector<int>deg(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pc(v[i]&v[j])<=2)deg[i]++,deg[j]++;id.resize(n);iota(id.begin(),id.end(),0);sort(id.begin(),id.end(),[&](int i,int j){return deg[i]>deg[j];});a.assign(n,0);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pc(v[id[i]]&v[id[j]])<=2){a[i]|=U(1)<<j;a[j]|=U(1)<<i;}U all=n==128?~U(0):(U(1)<<n)-1;search(all,0);return abort?goal:best;}
};
struct Row{int i,j;uint32_t m;int orb,nc,ub;};
// Enumerate every clique of size within [low,high] in a point-local candidate list,
// bounding the list size. `complete=false` means the case must not be refuted.
struct Enum{vector<U>a;int lo,hi,n;vector<int>path;vector<vector<int>>out;bool complete=true;int maxout;
 void dfs(U P){if(!complete)return;if((int)path.size()>=lo){out.push_back(path);if((int)out.size()>maxout){complete=false;return;}}if((int)path.size()==hi)return;if((int)path.size()+pc128(P)<lo)return;
 int order[128],bounds[128],k=0,c=0;U Q=P;while(Q){c++;U R=Q;while(R){int v=low(R);U b=U(1)<<v;R&=~b;Q&=~b;R&=~a[v];order[k]=v;bounds[k++]=c;}}
 while(k){--k;if((int)path.size()+bounds[k]<lo||!complete)return;int v=order[k];path.push_back(v);dfs(P&a[v]);path.pop_back();P&=~(U(1)<<v);}}
 void run(const vector<u>&v,int l,int h,int cap){n=v.size();lo=l;hi=h;maxout=cap;if(n>128){complete=false;return;}a.assign(n,0);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(pc(v[i]&v[j])<=2){a[i]|=U(1)<<j;a[j]|=U(1)<<i;}dfs(n==128?~U(0):(U(1)<<n)-1);}
};
int main(int argc,char**argv){int step=argc>1?atoi(argv[1]):1;int maxrows=argc>2?atoi(argv[2]):0;long long lim=argc>3?atoll(argv[3]):10000;ifstream f("pair-flags.txt");int n;f>>n;for(int i=0;i<n;i++){Flag a;f>>a.type;for(int j=0,v;j<15;j++){f>>v;a.rows.push_back(v);}F.push_back(a);}for(int b=0;b<65536;b++)if(pc(b)==5)C.push_back(b);for(int j=0;j<NC;j++)for(u t=C[j];t;t=(t-1)&C[j])if(pc(t)==3)blocks[t][j/64]|=1ull<<(j%64);for(int a=0;a<65536;a++)if(pc(a)==4)for(int j=0;j<NW;j++)for(u t=a;t;t=(t-1)&a)if(pc(t)==3)blocks[a][j]|=blocks[t][j];for(int i=0;i<n;i++){for(int j=0;j<NW;j++){W b=0;for(int k=0;k<5;k++)b|=blocks[7<<(3*k)][j];for(auto v:F[i].rows)b|=blocks[v][j];base[i][j]=~b;}base[i][NW-1]&=((1ull<<(NC%64))-1);}
ifstream g(argc>4?argv[4]:"branch-pilot-unknown.txt");Row r;long long raw=0,count=0,alive=0,zero=0,totalnodes=0,timeouts=0;map<int,long long>H;ofstream out("third-core-pilot-unknown.txt");while(g>>r.i>>r.j>>r.m>>r.orb>>r.nc>>r.ub){if(raw++%step)continue;if(maxrows&&count>=maxrows)break;++count;auto A=base[r.i];vector<u>B=F[r.i].rows;for(u b:F[r.j].rows){u w=move(b,r.m);B.push_back(w);for(int k=0;k<NW;k++)A[k]&=~blocks[w][k];}for(int k=0;k<5;k++)B.push_back(7<<(3*k));int d[16]={};for(u b:B)for(int i=0;i<16;i++)if(b>>i&1)d[i]++;vector<u>V[16];int nc=0;for(int k=0;k<NW;k++){W w=A[k];nc+=__builtin_popcountll(w);while(w){int v=64*k+__builtin_ctzll(w);w&=w-1;for(u b=C[v];b;b&=b-1)V[__builtin_ctz(b)].push_back(C[v]);}}assert(nc==r.nc);
int sum=185;int caps[16];vector<int>order(16);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int a,int b){return V[a].size()-(20-d[a])<V[b].size()-(20-d[b]);});for(int p:order){MC mc;int cap=20-d[p];caps[p]=mc.solve(V[p],cap,lim);totalnodes+=mc.nodes;timeouts+=mc.abort;sum-=cap-caps[p];}if(sum<175){zero++;continue;}

// For every 70-code and every degree-20 x there are >=2 other degree-20 points
// with d(x,z)=5. x,y are already fixed; at least one further such z must be full.
// Try each eligible z, enumerate its saturated local cliques exactly, then test rest.
int dx[16]={};for(u b:F[r.i].rows)for(int k=0;k<16;k++)if(b>>k&1)dx[k]++;for(int h=0;h<15;h++)dx[h]++;
// At least six nonanchor points must reach degree 20. Consequently every
// subset of H of size |H|-5 has a full point. Either anchor also supplies
// a mandatory saturated full neighbor. Choose the cheapest of these covers.
int dy[16]={};for(u b:F[r.j].rows){u w=move(b,r.m);for(int k=0;k<16;k++)if(w>>k&1)dy[k]++;}for(int h=0;h<15;h++)dy[h]++;
vector<int>Hfull,AX,AY;for(int z=0;z<16;z++)if(caps[z]==20-d[z]){Hfull.push_back(z);if(dx[z]==5)AX.push_back(z);if(dy[z]==5)AY.push_back(z);}
if(Hfull.size()<6||AX.empty()||AY.empty()){zero++;continue;}
// Build a safe supergraph of potentially saturated pairs. For a pair of
// residual coordinates, each extra incident block consumes three distinct
// further coordinates; union of available triples bounds how many can fit.
int co[16][16]={};u support[16][16]={};for(u b:B)for(int a=0;a<16;a++)if(b>>a&1)for(int c=0;c<a;c++)if(b>>c&1)co[a][c]++;
// Use local lists to construct pair unions.
for(int a=0;a<16;a++)for(u b:V[a])for(int c=0;c<a;c++)if(b>>c&1)support[a][c]|=b&~((1u<<a)|(1u<<c));
uint32_t graph[18]={};auto edge=[&](int a,int b){graph[a]|=1u<<b;graph[b]|=1u<<a;};edge(16,17);
for(int a:Hfull){if(dx[a]==5)edge(a,16);if(dy[a]==5)edge(a,17);for(int c:Hfull)if(c<a&&co[a][c]+pc(support[a][c])/3>=5)edge(a,c);}
uint32_t Hmask=(1u<<16)|(1u<<17);for(int a:Hfull)Hmask|=1u<<a;
auto core=[&](uint32_t P){bool changed=true;while(changed){changed=false;for(int a=0;a<18;a++)if((P>>a&1)&&__builtin_popcount(P&graph[a])<2){P&=~(1u<<a);changed=true;}}return P;};
auto possible=[&](uint32_t P){P=core(P);return (P&(3u<<16))==(3u<<16)&&__builtin_popcount(P)>=8;};
Hmask=core(Hmask);if(!possible(Hmask)){zero++;continue;}
Hfull.erase(remove_if(Hfull.begin(),Hfull.end(),[&](int a){return !(Hmask>>a&1);}),Hfull.end());
AX.erase(remove_if(AX.begin(),AX.end(),[&](int a){return !(Hmask>>a&1);}),AX.end());
AY.erase(remove_if(AY.begin(),AY.end(),[&](int a){return !(Hmask>>a&1);}),AY.end());
vector<Enum> lists(16);vector<int>cost(16,100000000);
for(int z:Hfull){int target=20-d[z];lists[z].run(V[z],target,target,50000);if(lists[z].complete)cost[z]=lists[z].out.size();}
sort(Hfull.begin(),Hfull.end(),[&](int a,int b){return cost[a]<cost[b];});vector<int>freecover(Hfull.begin(),Hfull.begin()+Hfull.size()-5);
auto weight=[&](const vector<int>&v){long long c=0;for(int z:v)c+=cost[z];return c;};
vector<int>Z=freecover;for(auto &c:{AX,AY})if(weight(c)<weight(Z))Z=c;
// Greedily remove cheapest full candidates until remaining potential graph
// cannot contain eight full vertices including both anchors.
vector<int>cut;uint32_t rem=Hmask;for(int a:Hfull){cut.push_back(a);rem&=~(1u<<a);if(!possible(rem))break;}
if(!possible(rem)&&weight(cut)<weight(Z))Z=cut;
vector<u>all;for(int k=0;k<NW;k++){W w=A[k];while(w){int v=64*k+__builtin_ctzll(w);w&=w-1;all.push_back(C[v]);}}
bool unknown=false;for(int z:Z){Enum &en=lists[z];if(!en.complete){unknown=true;continue;}for(auto ids:en.out){vector<u>S;for(int v:ids)S.push_back(V[z][v]);vector<u>newv;for(u b:all)if(!(b>>z&1)&&all_of(S.begin(),S.end(),[&](u v){return pc(b&v)<=2;}))newv.push_back(b);int goal=35-S.size();if((int)newv.size()<goal)continue;
 int cap[16],supply[16]={};for(int p=0;p<16;p++)cap[p]=20-d[p];for(u b:S)for(int p=0;p<16;p++)if(b>>p&1)cap[p]--;for(u b:newv)for(int p=0;p<16;p++)if(b>>p&1)supply[p]++;int U=0;for(int p=0;p<16;p++)U+=min(cap[p],supply[p]);if(U<5*goal)continue;
 MC mc;int m=mc.solve(newv,goal,lim);totalnodes+=mc.nodes;timeouts+=mc.abort;if(m>=goal){if(mc.abort||newv.size()>128){unknown=true;continue;}
 vector<int>ans;for(int k=0;k<5;k++)ans.push_back((1<<16)|(1<<17)|(7<<(3*k)));for(u b:F[r.i].rows)ans.push_back((1<<16)|b);for(u b:F[r.j].rows)ans.push_back((1<<17)|move(b,r.m));for(u b:S)ans.push_back(b);for(int h:mc.bestpath)ans.push_back(newv[mc.id[h]]);assert(ans.size()==70);for(int a=0;a<70;a++)for(int b=0;b<a;b++)assert(__builtin_popcount(ans[a]&ans[b])<=2);ofstream ff("glue-third-candidate.txt");for(int b:ans)ff<<bitset<18>(b)<<'\n';cerr<<"FOUND 70 after "<<count<<" cases\n";return 0;}}}
if(unknown){alive++;out<<r.i<<' '<<r.j<<' '<<r.m<<' '<<r.orb<<' '<<r.nc<<' '<<sum/5<<'\n';}else ++zero;H[Z.size()]++;if(count%100==0)cerr<<"sample "<<count<<" refuted "<<zero<<" alive "<<alive<<" nodes "<<totalnodes<<" timeouts "<<timeouts<<'\n';}cerr<<"TOTAL "<<count<<" refuted "<<zero<<" alive "<<alive<<" nodes "<<totalnodes<<" timeouts "<<timeouts<<'\n';for(auto[u,n]:H)if(u<50)cerr<<"cliques "<<u<<" count "<<n<<'\n';}
