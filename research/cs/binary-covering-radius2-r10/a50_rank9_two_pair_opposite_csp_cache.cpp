#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,2>;
void sb(M&m,int x){m[x>>6]|=1ULL<<(x&63);}bool get(M m,int x){return m[x>>6]>>(x&63)&1;}int pc(M m){return __builtin_popcountll(m[0])+__builtin_popcountll(m[1]);}M inter(M a,M b){return {a[0]&b[0],a[1]&b[1]};}M un(M a,M b){return {a[0]|b[0],a[1]|b[1]};}int first(M m){return m[0]?__builtin_ctzll(m[0]):64+__builtin_ctzll(m[1]);}void rm(M&m,int x){m[x>>6]&=~(1ULL<<(x&63));}
U perm(U a,int v){if(v&1)a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);if(v&2)a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);if(v&4)a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);if(v&8)a=((a&0x00ff00ff00ff00ffULL)<<8)|((a>>8)&0x00ff00ff00ff00ffULL);if(v&16)a=((a&0x0000ffff0000ffffULL)<<16)|((a>>16)&0x0000ffff0000ffffULL);if(v&32)a=(a<<32)|(a>>32);return a;}
M sh(M a,int v){return {perm(a[v>>6],v&63),perm(a[(v>>6)^1],v&63)};}
vector<int>elts(M a){vector<int>R;for(int i=0;i<2;i++)for(U z=a[i];z;z&=z-1)R.push_back(64*i+__builtin_ctzll(z));return R;}
M TM[128],adj[3][128];U parity[128];int pro[128],d1,d2;vector<int>H,rep;
long long nodes,leaves,parpass,compass;bool aper,has4;bool caphit;const long long CAP=20000000;set<M>out;
int mincost(M C){int z=0;for(int x:rep){int c=0,n=0;for(int j=0;j<(int)H.size();j++)if(get(C,x^H[j])){c|=1<<j;n++;}
 if(!n)continue;if(H.size()==2||n==1){z++;continue;}
 if(n>=3){z+=2;continue;}int a=__builtin_ctz(c),b=__builtin_ctz(c&(c-1));int d=H[a]^H[b];z+=d==d1||d==d2?1:2;
 }return z;}
M canon(M P){M m=P;for(int x:elts(P))m=min(m,sh(P,x));return m;}
int rr[128];
void leaf(M cov,M P,U par){
 leaves++;int w=__builtin_popcountll(par);if(w>4||(aper&&w==2)||(aper&&!has4&&w!=0))return;parpass++;M hole{~cov[0],~cov[1]};if(mincost(hole)>18)return;compass++;out.insert(canon(P));
}
void complete(M C,M cov,M P,U par,int n){
 if(++nodes>CAP){caphit=true;return;}if(!n){leaf(cov,P,par);return;}if(pc(C)<n)return;
 while(pc(C)>=n){int x=first(C);rm(C,x);M B=P;sb(B,x);complete(inter(C,adj[0][x]),un(cov,TM[x]),B,par^parity[x],n-1);if(caphit)return;}
}
void comps(){
 M P{1,0};complete(adj[0][0],TM[0],P,parity[0],7);if(caphit)return;
 for(int d=1;d<128;d++)if(rr[d]==1||rr[d]==2){M base=P;sb(base,d);M cov=un(TM[0],TM[d]),C=inter(adj[0][0],adj[0][d]);U par=parity[0]^parity[d];
  complete(C,cov,base,par,6);if(caphit)return;
  if(rr[d]!=1)continue;
  // Single connected three-centre component. Exact remaining five.
  for(int a=1;a<128;a++)if(a!=d&&(rr[a]||rr[a^d])){
   M cov3=un(cov,TM[a]);if(pc(cov3)<32)continue;M B=base;sb(B,a);complete(inter(C,adj[0][a]),cov3,B,par^parity[a],5);if(caphit)return;
  }
  // Two disjoint double components. Exact remaining four.
  for(int a:elts(C))for(int b:elts(C))if(b>a&&rr[a^b]==1){M B=base;sb(B,a);sb(B,b);complete(inter(inter(C,adj[0][a]),adj[0][b]),un(un(cov,TM[a]),TM[b]),B,par^parity[a]^parity[b],4);if(caphit)return;}
 }
}
int oc[16][16],pm[16][16];
void costs(){int M=1<<H.size();int j1=find(H.begin(),H.end(),d1)-H.begin(),j2=find(H.begin(),H.end(),d2)-H.begin();
 auto spread=[&](int a,int j){int r=a;for(int i=0;i<(int)H.size();i++)if(a>>i&1)r|=1<<(i^j);return r;};
 for(int c=0;c<M;c++)for(int f=0;f<M;f++){oc[c][f]=99;pm[c][f]=0;for(int a=0;a<M;a++)for(int b=0;b<M;b++){
  if(c&~(spread(a,j1)|spread(b,j2)))continue;if(f&~(spread(a,j2)|spread(b,j1)))continue;
  int x=__builtin_popcount(a),y=__builtin_popcount(b);oc[c][f]=min(oc[c][f],x+y);pm[c][f]|=1<<(5*x+y);
 }}}
M sumset(M a,M b){M r{};for(int x:elts(a))r=un(r,sh(b,x));return r;}
void wht(int*a,int N){for(int s=1;s<N;s*=2)for(int i=0;i<N;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
struct Pack{M p,C;array<U,8>prof;int canon;};
long long profs,passprof,fullchecks,cachehits;bool finishcap;unordered_set<string>rejectcache;
M neg(M a){return {~a[0],~a[1]};}bool full(M a){return a[0]==~0ULL&&a[1]==~0ULL;}
bool finish(vector<int>const&T,int N,M P,M Q,vector<pair<int,int>>const&patterns){
 int j1=find(H.begin(),H.end(),d1)-H.begin(),j2=find(H.begin(),H.end(),d2)-H.begin(),K=H.size();
 auto spread=[&](int a,int j){int r=a;for(int i=0;i<K;i++)if(a>>i&1)r|=1<<(i^j);return r;};
 vector<pair<int,int>>opt[64][5][5];vector<pair<int,int>>pop[64];int O=1<<K;
 for(int i=0;i<N;i++){auto [c,f]=patterns[i];for(int a=0;a<O;a++)for(int b=0;b<O;b++){
  if(c&~(spread(a,j1)|spread(b,j2)))continue;if(f&~(spread(a,j2)|spread(b,j1)))continue;int x=__builtin_popcount(a),y=__builtin_popcount(b);
  if(opt[i][x][y].empty())pop[i].push_back({x,y});opt[i][x][y].push_back({a,b});
 }}
 vector<int>order(N);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int i,int j){return pop[i].size()<pop[j].size();});
 // exact count DP over remaining orbits
 bool D[65][10][10]={};D[N][0][0]=true;for(int i=N-1;i>=0;i--)for(int a=0;a<=9;a++)for(int b=0;b<=9;b++)for(auto [x,y]:pop[order[i]])if(x<=a&&y<=b&&D[i+1][a-x][b-y]){D[i][a][b]=true;break;}
 if(!D[0][9][9])return false;
 // Exact per-orbit option feasibility from global 9+9 totals.
 bool pre[65][10][10]={};pre[0][0][0]=true;
 for(int i=0;i<N;i++)for(int a=0;a<=9;a++)for(int b=0;b<=9;b++)if(pre[i][a][b])for(auto [x,y]:pop[order[i]])if(a+x<=9&&b+y<=9)pre[i+1][a+x][b+y]=true;
 for(int i=0;i<N;i++){auto &v=pop[order[i]];v.erase(remove_if(v.begin(),v.end(),[&](auto z){auto [x,y]=z;for(int a=0;a+x<=9;a++)for(int b=0;b+y<=9;b++)if(pre[i][a][b]&&D[i+1][9-a-x][9-b-y])return false;return true;}),v.end());if(v.empty())return false;}
 // For any difference, projected orbit pairs are disjoint. Bound actual pair count by maximizing
 // over the local allowable A,B population choices separately in each orbit pair.
 int fixed[64][8]={};for(int x:T)fixed[pro[x]][0]++;fixed[0][1]++;fixed[pro[d1]][1]++;fixed[0][2]++;fixed[pro[d2]][2]++;
 for(int x:elts(P))fixed[pro[x]][5]++;for(int x:elts(Q))fixed[pro[x]][6]++;
 vector<array<int,8>>vv[64];for(int i=0;i<N;i++)for(auto [a,b]:pop[i]){array<int,8>r;copy(fixed[i],fixed[i]+8,r.begin());r[4]=a;r[7]=b;vv[i].push_back(r);}
 string key;for(int i=0;i<N;i++){key.push_back(fixed[i][5]);key.push_back(fixed[i][6]);uint32_t m=0;for(auto[a,b]:pop[i])m|=1u<<(5*a+b);for(int j=0;j<4;j++)key.push_back((m>>(8*j))&255);}
 if(rejectcache.count(key)){cachehits++;return false;}long long profbefore=profs;

 for(int q:{7,5,6,4,3,1,2,0})for(int u=0;u<N;u++){
  int upper=0;for(int i=0;i<N;i++){int j=i^u;if(i>j)continue;int mx=0;
   if(i==j){for(auto &a:vv[i]){int t=0;if(q==0){for(int v:a)t+=v*(v-1)/2;}else for(int g=0;g<8;g++)if(g<(g^q))t+=a[g]*a[g^q];mx=max(mx,t);}}
   else for(auto&a:vv[i])for(auto&b:vv[j]){int t=0;for(int g=0;g<8;g++)t+=a[g]*b[g^q];mx=max(mx,t);}
   upper+=mx;if(upper>=K)break;
  }
  if(upper<(u||q?K:K-1)){rejectcache.insert(key);return false;}
 }

 vector<int>known;for(int x:T)known.push_back(pro[x]);known.push_back(N);known.push_back(N+pro[d1]);known.push_back(2*N);known.push_back(2*N+pro[d2]);
 for(int x:elts(P))known.push_back(5*N+pro[x]);for(int x:elts(Q))known.push_back(6*N+pro[x]);
 int c[512]={};for(int i=0;i<(int)known.size();i++)for(int j=0;j<i;j++)c[known[i]^known[j]]++;
 int a0[64]={},b0[64]={};M tm{},TD{};for(int x:T){sb(tm,x);for(int y:T)sb(TD,x^y);}sb(TD,d1);sb(TD,d2);
 M t1=un(tm,sh(tm,d1)),t2=un(tm,sh(tm,d2)),t3{1,0};sb(t3,d1);sb(t3,d2);sb(t3,d1^d2);
 M known0=un(un(TD,sumset(P,P)),sumset(Q,Q));M known3=un(t3,sumset(P,Q));
 bool found=false;vector<int>added;
 auto exact=[&](M A,M B){fullchecks++;
  if(!full(un(un(sumset(tm,A),un(P,sh(P,d1))),un(Q,sh(Q,d2)))))return false;
  if(!full(un(un(sumset(tm,B),un(Q,sh(Q,d1))),un(P,sh(P,d2)))))return false;
  if(!full(un(known3,sumset(A,B)))||!full(un(un(t1,sumset(A,P)),sumset(B,Q)))||!full(un(un(t2,sumset(A,Q)),sumset(B,P))))return false;
  if(!full(un(un(known0,sumset(A,A)),sumset(B,B))))return false;
  cout<<"WITNESS ";for(int x:T)cout<<x<<" ";cout<<128<<" "<<(128^d1)<<" "<<256<<" "<<(256^d2)<<" ";for(int x:elts(A))cout<<512+x<<" ";for(int x:elts(P))cout<<640+x<<" ";for(int x:elts(Q))cout<<768+x<<" ";for(int x:elts(B))cout<<896+x<<" ";cout<<endl;return true;};
 function<void(int,M,M)> tags=[&](int i,M A,M B){if(found||finishcap)return;if(i==N){if(fullchecks>2000000){finishcap=true;return;}if(exact(A,B))found=true;return;}
  int v=order[i];for(auto [a,b]:opt[v][a0[v]][b0[v]]){M X=A,Y=B;for(int j=0;j<K;j++){if(a>>j&1)sb(X,rep[v]^H[j]);if(b>>j&1)sb(Y,rep[v]^H[j]);}tags(i+1,X,Y);if(found||finishcap)return;}};
 struct Fac{int i,j;vector<vector<uint8_t>>v;};struct Con{int need;vector<Fac>fs;};
 vector<Con>constraints;vector<uint32_t>domains(N);
 for(int i=0;i<N;i++){assert(vv[i].size()<32);domains[i]=(1u<<vv[i].size())-1;}
 auto ctr=[&](auto const&a,auto const&b,int q,bool same){int t=0;if(same){if(!q){for(int v:a)t+=v*(v-1)/2;}else for(int g=0;g<8;g++)if(g<(g^q))t+=a[g]*a[g^q];}else for(int g=0;g<8;g++)t+=a[g]*b[g^q];return t;};
 for(int q:{7,5,6,4,3,1,2,0})for(int u=0;u<N;u++){
  int need=u||q?K:K-1;for(int i=0;i<N;i++){int j=i^u;if(i<=j)need-=ctr(fixed[i],fixed[j],q,i==j);}
  if(need<=0)continue;Con C{need,{}};int upper=0;
  for(int i=0;i<N;i++){int j=i^u;if(i>j)continue;int b=ctr(fixed[i],fixed[j],q,i==j);
   Fac f{i,j,{}};int mx=0;for(auto&a:vv[i]){vector<uint8_t>r;for(auto&z:vv[j]){int t=ctr(a,z,q,i==j)-b;assert(t>=0);r.push_back(min(need,t));mx=max(mx,min(need,t));}f.v.push_back(move(r));}
   if(mx){upper+=mx;C.fs.push_back(move(f));}
  }
  if(upper<need){rejectcache.insert(key);return false;}constraints.push_back(move(C));
 }
 function<bool(vector<uint32_t>&)>prop=[&](vector<uint32_t>&D){
  bool change=true;while(change){change=false;
   int mi[64][3],ma[64][3],L[3]={},R[3]={};for(int i=0;i<N;i++){for(int k=0;k<3;k++)mi[i][k]=99,ma[i][k]=0;
    for(uint32_t z=D[i];z;z&=z-1){int k=__builtin_ctz(z);auto[a,b]=pop[i][k];int vals[3]={a,b,a+b};for(int j=0;j<3;j++)mi[i][j]=min(mi[i][j],vals[j]),ma[i][j]=max(ma[i][j],vals[j]);}
    for(int j=0;j<3;j++)L[j]+=mi[i][j],R[j]+=ma[i][j];}
   int target[3]={9,9,18};for(int k=0;k<3;k++)if(L[k]>target[k]||R[k]<target[k])return false;
   for(int i=0;i<N;i++)for(uint32_t z=D[i];z;z&=z-1){int k=__builtin_ctz(z);auto[a,b]=pop[i][k];int vals[3]={a,b,a+b};bool ok=true;
    for(int j=0;j<3;j++)if(L[j]-mi[i][j]+vals[j]>target[j]||R[j]-ma[i][j]+vals[j]<target[j])ok=false;
    if(!ok){D[i]&=~(1u<<k);change=true;if(!D[i])return false;}}
   for(auto&con:constraints){int total=0;vector<int>mx(con.fs.size());for(int fi=0;fi<(int)con.fs.size();fi++){auto&f=con.fs[fi];int m=0;
    if(f.i==f.j){for(uint32_t a=D[f.i];a;a&=a-1){int x=__builtin_ctz(a);m=max(m,(int)f.v[x][x]);}}
    else for(uint32_t a=D[f.i];a;a&=a-1)for(uint32_t b=D[f.j];b;b&=b-1)m=max(m,(int)f.v[__builtin_ctz(a)][__builtin_ctz(b)]);
    mx[fi]=m;total+=m;
   }if(total<con.need)return false;int slack=total-con.need;
    for(int fi=0;fi<(int)con.fs.size();fi++)if(mx[fi]>slack){auto&f=con.fs[fi];int req=mx[fi]-slack;
     if(f.i==f.j){for(uint32_t a=D[f.i];a;a&=a-1){int x=__builtin_ctz(a);if(f.v[x][x]<req){D[f.i]&=~(1u<<x);change=true;}}if(!D[f.i])return false;}
     else {for(uint32_t a=D[f.i];a;a&=a-1){int x=__builtin_ctz(a);bool ok=false;for(uint32_t b=D[f.j];b;b&=b-1)if(f.v[x][__builtin_ctz(b)]>=req){ok=true;break;}if(!ok){D[f.i]&=~(1u<<x);change=true;}}
      if(!D[f.i])return false;
      for(uint32_t b=D[f.j];b;b&=b-1){int y=__builtin_ctz(b);bool ok=false;for(uint32_t a=D[f.i];a;a&=a-1)if(f.v[__builtin_ctz(a)][y]>=req){ok=true;break;}if(!ok){D[f.j]&=~(1u<<y);change=true;}}
      if(!D[f.j])return false;
     }
    }
   }
  }
  return true;
 };
 function<void(vector<uint32_t>)>dfs=[&](vector<uint32_t>D){if(found||finishcap)return;if(!prop(D))return;int best=-1;for(int i=0;i<N;i++)if(__builtin_popcount(D[i])>1&&(best<0||__builtin_popcount(D[i])<__builtin_popcount(D[best])))best=i;
  if(best<0){profs++;passprof++;for(int i=0;i<N;i++){auto[a,b]=pop[i][__builtin_ctz(D[i])];a0[i]=a;b0[i]=b;}tags(0,{},{});return;}
  for(uint32_t z=D[best];z;z&=z-1){uint32_t v=z&-z;auto Q=D;Q[best]=v;dfs(Q);if(found||finishcap)return;}
 };

 dfs(domains);if(profs==profbefore&&!finishcap)rejectcache.insert(key);return found||finishcap;
}
long long pairtests,dptests;bool pairpossible(vector<int>const&T,int N){if(out.size()<2)return false;
 int th[64]={};for(int x:T)th[pro[x]]++;wht(th,N);vector<int>strong;for(int u=1;u<N;u++)if(abs(th[u])>=6)strong.push_back(u);
 U phase[64]={};for(int d=0;d<N;d++)for(int i=0;i<(int)strong.size();i++)if(__builtin_parity(d&strong[i]))phase[d]|=1ULL<<i;
 unordered_map<string,vector<Pack>>groups;
 for(M p:out){auto V=elts(p);int bh[64]={},cnt[64]={};for(int x:V){bh[pro[x]]++;for(int y:T)cnt[pro[x^y]]++;}wht(bh,N);
 string key;U nz=0,sg=0;for(int i=0;i<(int)strong.size();i++){int x=bh[strong[i]];key.push_back(abs(x));if(x){nz|=1ULL<<i;if(x>0)sg|=1ULL<<i;}}
 U best=~0ULL;int g=0;for(int d=0;d<N;d++){U q=sg^(phase[d]&nz);if(q<best){best=q;g=d;}}
 for(int i=0;i<8;i++)key.push_back((best>>(8*i))&255);Pack P{};P.p=sh(p,rep[g]);M cov{};for(int x:elts(P.p))cov=un(cov,TM[x]);P.C={~cov[0],~cov[1]};P.canon=g;
 for(int i=0;i<N;i++){assert(cnt[i]<=8);for(int j=0;j<cnt[i];j++)P.prof[j]|=1ULL<<(i^g);}groups[key].push_back(P);
 }
 costs();int mincross=H.size()==2?45:43;
 for(auto &[key,R]:groups){if(R.size()<2)continue;U nz=0;for(int i=0;i<(int)strong.size();i++)if(key[i])nz|=1ULL<<i;vector<int>st;for(int d=0;d<N;d++)if(!(phase[d]&nz))st.push_back(d);
 for(int i=0;i<(int)R.size();i++)for(int j=0;j<i;j++){
  if(pc(sumset(R[i].p,R[j].p))<mincross)continue;pairtests++;
  for(int d:st){int loss=0;for(int l=0;l<8;l++){loss+=__builtin_popcountll(R[i].prof[l]^perm(R[j].prof[l],d));if(loss>8)break;}if(loss>8)continue;
   for(int h:H){M C1=R[i].C,C2=sh(R[j].C,rep[d]^h);int cost=0;vector<pair<int,int>>patterns;
    for(int x:rep){int c=0,f=0;for(int j=0;j<(int)H.size();j++){if(get(C1,x^H[j]))c|=1<<j;if(get(C2,x^H[j]))f|=1<<j;}cost+=oc[c][f];if(cost>18)break;patterns.push_back({c,f});}
    if(cost>18)continue;dptests++;
    // DP on 9+9 extra populations. Each H orbit independent for cross coverage.
    int dp[10]={1};for(auto [c,f]:patterns){int next[10]={};int bits=pm[c][f];for(int a=0;a<=9;a++)if(dp[a])for(int x=0;x<=4&&a+x<=9;x++)for(int y=0;y<=4;y++)if((bits>>(5*x+y))&1)next[a+x]|=(dp[a]<<y)&1023;copy(next,next+10,dp);}
    if(dp[9]&(1<<9)){M P=R[i].p,Q=sh(R[j].p,rep[d]^h);if(finish(T,N,P,Q,patterns))return true;}
   }
  }
 }}
 return false;
}
int main(int argc,char**argv){int cap=argc>1?atoi(argv[1]):999999;unordered_set<int>live;{ifstream f("a50-rank9-two-pair-screen.log");string l;while(getline(f,l)){istringstream in(l);int id,np,a,b,c,d;string s;in>>id>>s>>np>>s>>a>>b>>c>>d;if(in&&d&&(id==2031||id==2155))live.insert(id);}}
 ifstream in("a50-rank9-pairblock-shapes.in");int id,n1,total=0;long long work=0;int closed=0,caps=0;auto now=chrono::steady_clock::now();while(in>>id>>n1>>d1>>d2){vector<int>T(14-n1);for(int&x:T)in>>x;if(n1!=2||!live.count(id))continue;
 H={0,d1};if(d2!=d1){H.push_back(d2);H.push_back(d1^d2);}map<int,int>ix;rep.clear();int N=0;for(int x=0;x<128;x++){int a=127;for(int y:H)a=min(a,x^y);if(!ix.count(a)){ix[a]=N++;rep.push_back(a);}pro[x]=ix[a];}
 fill(rr,rr+128,0);for(int i=0;i<12;i++)for(int j=0;j<i;j++)rr[T[i]^T[j]]++;
 for(int x=0;x<128;x++){TM[x]={};parity[x]=0;for(int y:T){sb(TM[x],x^y);parity[x]^=1ULL<<pro[x^y];}
  for(int k=0;k<3;k++){adj[k][x]={};for(int y=0;y<128;y++)if(x!=y&&rr[x^y]<=k)sb(adj[k][x],y);}}
 U tau=0;for(int x:T)tau^=1ULL<<pro[x];aper=true;for(int d=1;d<N;d++)if(perm(tau,d)==tau)aper=false;
 has4=true;if(aper){has4=false;unordered_set<U>seen;for(int a=0;a<N&&!has4;a++)for(int b=0;b<a;b++)if(!seen.insert(perm(tau,a)^perm(tau,b)).second){has4=true;break;}}
 nodes=leaves=parpass=compass=0;caphit=false;out.clear();comps();work+=nodes;pairtests=dptests=profs=passprof=fullchecks=cachehits=0;finishcap=false;rejectcache.clear();bool possible=caphit||pairpossible(T,N);
 if(caphit)caps++;else if(!possible)closed++;
 cout<<id<<" "<<(caphit?"CAP":!possible?"NO":"LIVE")<<" sets "<<out.size()<<" nodes "<<nodes<<" leaves "<<leaves<<" parity "<<parpass<<" complement "<<compass<<" pair "<<pairtests<<" dp "<<dptests<<" profiles "<<profs<<" passprof "<<passprof<<" fullchecks "<<fullchecks<<" finishcap "<<finishcap<<" cache "<<cachehits<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 if(++total>=cap)break;
 }
 cerr<<"total "<<total<<" closed "<<closed<<" cap "<<caps<<" nodes "<<work<<endl;
}
