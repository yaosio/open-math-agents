// Fast exact integer marginal-profile filter (no SAT optimizer).
// Matches joint_quadratic_marginal_mod27_sym.py; optional stronger F6 gap.
#include<bits/stdc++.h>
using namespace std;
struct O{int r,g,f,z;bool operator<(const O&b)const{return tie(r,g,f,z)<tie(b.r,b.g,b.f,b.z);}};
using Key=pair<int,int>;using Table=map<Key,vector<O>>;
vector<array<uint8_t,3>>T(14348907,{255,255,255});int pw[15],Eidx[7][7];vector<Key>E;vector<array<int,3>>tri,te;vector<int>inc[21];vector<pair<int,int>>links[21];vector<int>se[7];int gap=78;vector<array<uint8_t,9>>Ttrace(14348907);map<int,int>demand;bool use_balanced=false;unordered_set<uint64_t>balanced;
using Mark=array<array<int8_t,8>,4>;unordered_map<uint64_t,Mark>marked;
int minAfter(uint64_t k,int v){if(v>=4)return v;auto it=marked.find(k);if(it==marked.end())return 4;for(int r=v;r<4;r++)if(it->second[r][0]>=0)return r;return 4;}
uint64_t bkey(int a,int b,int c){return (uint64_t(a)<<14|uint64_t(b)<<7|uint64_t(c))<<27;}
uint64_t optkey(int r,int g,int f){return uint64_t(2*f+g+1)<<(9*(2-r));}
array<uint8_t,3> get(int m){auto &v=T[m];if(v[0]!=255)return v;for(int k:pw)if(m/k%3==2){auto a=get(m-2*k),b=get(m-k);for(int i=0;i<3;i++)v[i]=min(a[i],b[i]);return v;}abort();}
array<uint8_t,9> gettrace(int m){auto &v=Ttrace[m];if(v[0]!=255)return v;for(int k:pw)if(m/k%3==2){auto a=gettrace(m-2*k),b=gettrace(m-k);for(int i=0;i<9;i++)v[i]=min(a[i],b[i]);return v;}abort();}
int sumset(int a,int b){int u=0;for(int z=0;z<3;z++)if(b>>z&1)u|=((a<<z)|(a>>(3-z)))&7;return u;}
int tracecost(int q,int c,int base,int mask){auto v=gettrace(q);int res=(c%3+3)%3,m=999;for(int z=0;z<3;z++)if(mask>>z&1){int x=(base+9*z)%27;if(x<0)x+=27;assert(x%9==1+3*res);m=min(m,int(v[3*res+x/9]));}return m;}
int zcount(int a){switch(a){case 21:return 28;case 14:return 36;case 9:return 34;case 8:return 30;case 6:return 31;case 4:return 35;case 5:return 36;case 2:return 33;case 1:return 32;case 0:return 34;default:return -999;}}
int divceil9(int a){return a<=0?0:(a+8)/9;}
int cost(int q,int s){return int(get(q)[(s%3+3)%3]);}
// A lower cost array L_T can supply at most sum_{T contains i}L_T
// marked high excess to axis i. The remaining slack has <=3 total
// axis contributions per unit and <=1 per individual axis. Permit
// one exceptional axis: drop largest demand deficit (safe relaxation).
bool ownerSlack(const array<int,7>&p,int R,int rt,const int*aa){
 if(rt>R)return false;int sum=0,largest=0,second=0,spare=R-rt;
 for(int j=0;j<7;j++){auto it=demand.find(p[j]);assert(it!=demand.end());int z=max(0,it->second-aa[j]);sum+=z;if(z>=largest){second=largest;largest=z;}else second=max(second,z);}
 return sum-largest<=3*spare&&second<=spare;
}
// Exact low-cost marked-supply possibilities, relaxed independently by
// triple. For r>=4 optimistic all high excess useful in each axis.
// Additional slack DP is over total R only; no actual profile lost.
bool markedPossible(const array<int,7>&p,int R,int rt,const int*L,const uint64_t*K,int depth){
 int spare=R-rt;if(spare<0)return false;if(spare>2&&depth!=0&&depth<21)return true;
 int d[7],sum=0,mx=0;for(int i=0;i<7;i++){d[i]=demand.at(p[i]);sum+=d[i];mx=max(mx,d[i]);}
 auto test=[&](int exception,int need){
  int D[25],N[25];fill(D,D+25,-999);D[0]=0;
  for(int t=0;t<35;t++){auto a=tri[t];int m=0;for(int j=0;j<3;j++)if(a[j]!=exception)m|=1<<j;auto it=marked.find(K[t]);
   int value[25];int k=__builtin_popcount((unsigned)m),prod=1,mc[3];for(int j=0;j<3;j++){int x=p[a[j]];mc[j]=(x==0||x==2||x==5||x==6)?1:2;prod*=m>>j&1?mc[j]:3;}
   for(int z=0;z<=spare;z++){int c=L[t]+z;if(c<4)value[z]=(it==marked.end()?-999:int(it->second[c][m]));else{value[z]=k*c;if(k>=2)value[z]=min(value[z],(k-1)*c+prod);auto pb=[&](int u,int v){int q=min(2*c,c+2*mc[u]*mc[v]);if(mc[u]==1&&mc[v]==1){auto deficit=[&](int j){return p[a[j]]==0?2:p[a[j]]==2?1:0;};int d=deficit(u),e=deficit(v);int h=min({c,(c+min(d,e))/2,(c+d+e)/3});q=min(q,c+h);}else if(mc[u]+mc[v]==3){int w=mc[u]==2?u:v,x=p[a[w]],d=x==1?4:x==4?3:(x==8||x==9)?2:x==14?1:0;q=min(q,c+(c+d)/2);}return q;};if(k==2){int u=-1,v=-1;for(int j=0;j<3;j++)if(m>>j&1){if(u<0)u=j;else v=j;}value[z]=min(value[z],pb(u,v));}if(k==3)value[z]=min(value[z],(pb(0,1)+pb(1,2)+pb(0,2))/2);}}
   fill(N,N+25,-999);for(int i=0;i<=spare;i++)if(D[i]>=0)for(int z=0;z+i<=spare;z++)if(value[z]>=0)N[i+z]=max(N[i+z],D[i]+value[z]);copy(N,N+25,D);
  }return *max_element(D,D+spare+1)>=need;
 };
 if(!test(-1,sum-mx))return false;
 if(depth<21)return true;
 for(int e=0;e<7;e++)if(test(e,sum-d[e]))return true;return false;
}
struct Exact{
 int R,f2,f6,s,totn=0,minF2,K,baseF,foundF2=-1;vector<pair<int,int>>targets;uint64_t reach3[22]={},targetMask=0;array<int,7>p;const Table &tt;bool modular;int zm[21],base[7];
 vector<O>opts[21];int fs[21],rs[21],gs[21],mf[21],order[21],rem[22],trsum[35],qi[7],zr[7]={},res[7],tar[7],suf[22][7];O chosen[21];bool set[21]={};uint64_t trkey[35];vector<vector<Key>>sym;
 uint64_t nodes=0;bitset<512> reachable[22];int L[35],Ax[7]={},RT=0,RP=0,which[21]={},fm9[21]={};struct TD{int stride[3];vector<uint8_t> val;int at(int a,int b,int c)const{return val[a*stride[0]+b*stride[1]+c];}};TD D[35];
 int lower(int t){auto a=te[t];return D[t].at(which[a[0]],which[a[1]],which[a[2]]);}
 void buildDom(int t){auto a=te[t];auto b=tri[t];auto &d=D[t];d.stride[2]=1;d.stride[1]=opts[a[2]].size()+1;d.stride[0]=(opts[a[1]].size()+1)*d.stride[1];d.val.assign((opts[a[0]].size()+1)*d.stride[0],255);uint64_t baseK=bkey(p[b[0]],p[b[1]],p[b[2]]);int sp=p[b[0]]+p[b[1]]+p[b[2]];
  for(int i=0;i<(int)opts[a[0]].size();i++)for(int j=0;j<(int)opts[a[1]].size();j++)for(int k=0;k<(int)opts[a[2]].size();k++){O x=opts[a[0]][i],y=opts[a[1]][j],z=opts[a[2]][k];int v=minAfter(baseK+optkey(0,x.g,x.f)+optkey(1,y.g,y.f)+optkey(2,z.g,z.f),max({divceil9(sp+x.f+y.f+z.f-21),x.r,y.r,z.r}));assert(v<255);int q[3]={(i+1)*d.stride[0],(j+1)*d.stride[1],k+1};for(int m=0;m<8;m++){int off=0;for(int h=0;h<3;h++)if(m>>h&1)off+=q[h];d.val[off]=min(d.val[off],(uint8_t)v);}}
 }
 bool domainShave(){while(true){int C[35],Ct=0,ax[7]={},low[21],hi[21],rr[21],S=0,M=0,Pr=0;
  for(int j=0;j<21;j++){low[j]=rr[j]=999;hi[j]=0;for(O o:opts[j]){low[j]=min(low[j],o.f);hi[j]=max(hi[j],o.f);rr[j]=min(rr[j],o.r);}S+=low[j];M+=hi[j];Pr+=rr[j];}if(S>f2||M<minF2||Pr>1)return false;
  for(int t=0;t<35;t++){buildDom(t);C[t]=D[t].at(0,0,0);Ct+=C[t];for(int j:tri[t])ax[j]+=C[t];}if(!ownerSlack(p,R,Ct,ax))return false;
  bool changed=false;vector<O> keep[21];for(int e=0;e<21;e++)for(int oi=0;oi<(int)opts[e].size();oi++){O o=opts[e][oi];if(S+o.f-low[e]>f2||M+o.f-hi[e]<minF2||Pr+o.r-rr[e]>1)continue;int r=Ct,aa[7];copy(ax,ax+7,aa);for(int t:inc[e]){int j=find(te[t].begin(),te[t].end(),e)-te[t].begin();int d=D[t].val[(oi+1)*D[t].stride[j]]-C[t];r+=d;for(int k:tri[t])aa[k]+=d;}if(ownerSlack(p,R,r,aa))keep[e].push_back(o);}
  for(int j=0;j<21;j++){if(keep[j].empty())return false;changed|=keep[j].size()!=opts[j].size();}if(!changed)return true;for(int j=0;j<21;j++)opts[j]=move(keep[j]);
 }}
 void changeLower(int t,int v){int d=v-L[t];L[t]=v;RT+=d;for(int a:tri[t])Ax[a]+=d;}

 Exact(array<int,7>p,int R,const vector<pair<int,int>>&goals,const Table&tt):R(R),f2(goals.back().first),f6(goals.back().second),p(p),tt(tt),minF2(goals.front().first),K(f6-5*f2),targets(goals){s=accumulate(p.begin(),p.end(),0);modular=R<15;for(auto [x,y]:goals)assert(y==K+5*x);}
 bool canonical(){for(auto &v:sym)for(auto [a,b]:v){if(!set[a]||!set[b])break;if(chosen[b]<chosen[a])return false;if(chosen[a]<chosen[b])break;}return true;}
 int mod27(int x){return (x%27+27)%27;}
 int sumset9(int a,int b){int u=0;for(int z=0;z<9;z++)if(b>>z&1)u|=((a<<z)|(a>>(9-z)))&511;return u;}
 // Puncture one coordinate. E'_6 integer forces F6_o≡6+18R_o−14S_o−8F2_o (mod27).
 // Relax correlations between possible F2_o residues and R_o, retaining exact sum R_o=4R.
 int omissionCost(const int*qc,int cap){int spare=R-RT;if(spare<0)return cap+1;int C[7][8],lo=0;
  for(int o=0;o<7;o++){int m=1,sum=0;for(int j:se[o]){sum+=fs[j];if(!set[j]&&m!=511)m=sumset9(m,fm9[j]);}int r0=RT-Ax[o],S=s-p[o],best=999;
   for(int k=0;k<=spare;k++){int a=mod27(6+18*(r0+k)-14*S-8*sum-qc[o]),v=999;if(m==511)v=qc[o]+a%3;else for(int b=m;b;b&=b-1)v=min(v,qc[o]+(a+3*__builtin_ctz((unsigned)b))%27);C[o][k]=v;best=min(best,v);}lo+=best;if(lo>cap)return lo;}
  if(!spare)return lo;int a[29],b[29];fill(a,a+29,9999);a[0]=0;for(int o=0;o<7;o++){fill(b,b+29,9999);for(int d=0;d<=min(4*spare,o*spare);d++)if(a[d]<9999)for(int k=0;k<=spare&&d+k<=4*spare;k++)b[d+k]=min(b[d+k],a[d]+C[o][k]);copy(b,b+29,a);}return a[4*spare];
 }
 bool dfs(int i,int total,uint64_t bits){nodes++;if(total>f2||total+rem[i]<minF2||!canonical())return false;assert((total-baseF)%3==0);int shift=(total-baseF)/3;if(shift>=64)return false;bits&=reach3[i]<<shift;if(!bits)return false;

  if(5*RP>3*R||(R<=7&&RP>1)||!ownerSlack(p,R,RT,Ax))return false;
  int q=0,qc[7];for(int o=0;o<7;o++){if(modular){int m=1;for(int j:se[o]){m=sumset(m,zm[j]);if(m==7)break;}qc[o]=tracecost(qi[o],res[o],base[o],m);}else qc[o]=cost(qi[o],res[o]);q+=qc[o];}if(q>f6)return false;if(i>=10||R-RT<=1){q=max(q,omissionCost(qc,f6));if(q>f6)return false;}int needed=max(0,(q-K+4)/5),idx=max(0,(needed-baseF+2)/3);if(idx>=64)return false;bits&=~0ULL<<idx;if(!bits)return false;if(!markedPossible(p,R,RT,L,trkey,i))return false;
  if(i==21){int actual=K+5*total;bool scalar=true;for(int j=0;j<7;j++)scalar&=p[j]%3==p[0]%3;for(int j:gs){scalar&=j==0;if(actual<gap&&j!=0)return false;}if(actual<96&&scalar&&actual!=0&&actual!=72&&actual!=81&&actual!=90)return false;foundF2=total;return true;}
  int j=order[i],oldf=fs[j],oldr=rs[j],oldg=gs[j],oldz=zm[j];for(int oi=0;oi<(int)opts[j].size();oi++){O o=opts[j][oi];which[j]=oi+1;int prevL[5],zidx=0;RP+=o.r-oldr;int df=o.f-oldf;fs[j]=o.f;rs[j]=o.r;gs[j]=o.g;zm[j]=o.z;chosen[j]=o;set[j]=true;for(int t:inc[j]){trsum[t]+=df;if(use_balanced){int k=find(te[t].begin(),te[t].end(),j)-te[t].begin();trkey[t]+=optkey(k,o.g,o.f);}prevL[zidx++]=L[t];changeLower(t,lower(t));}for(auto [k,w]:links[j]){qi[k]+=(o.g-oldg)*w;}uint64_t cbits=bits;if(o.g){int needed=max(0,(gap-K+4)/5),idx=max(0,(needed-baseF+2)/3);cbits=idx>=64?0:cbits&(~0ULL<<idx);}if(cbits&&dfs(i+1,total+df,cbits))return true;RP-=o.r-oldr;zidx=0;for(auto [k,w]:links[j]){qi[k]-=(o.g-oldg)*w;}for(int t:inc[j]){trsum[t]-=df;if(use_balanced){int k=find(te[t].begin(),te[t].end(),j)-te[t].begin();trkey[t]-=optkey(k,o.g,o.f);}changeLower(t,prevL[zidx++]);}}
  fs[j]=oldf;rs[j]=oldr;gs[j]=oldg;zm[j]=oldz;which[j]=0;set[j]=false;return false;}
 bool rootShave(){assert(R<=7&&use_balanced);
  while(true){int low[21],hi[21],rr[21],S=0,M=0,Pr=0;for(int j=0;j<21;j++){low[j]=rr[j]=999;hi[j]=0;for(O o:opts[j]){low[j]=min(low[j],o.f);hi[j]=max(hi[j],o.f);rr[j]=min(rr[j],o.r);}S+=low[j];M+=hi[j];Pr+=rr[j];}if(S>f2||M<minF2||Pr>1)return false;
   int C[35],Ct=0,ax[7]={};for(int t=0;t<35;t++){auto a=te[t];auto b=tri[t];int f=p[b[0]]+p[b[1]]+p[b[2]];for(int j:a)f+=low[j];C[t]=minAfter(bkey(p[b[0]],p[b[1]],p[b[2]]),max({divceil9(f-21),rr[a[0]],rr[a[1]],rr[a[2]]}));Ct+=C[t];for(int j:b)ax[j]+=C[t];}if(!ownerSlack(p,R,Ct,ax))return false;
   bool changed=false;for(int e=0;e<21;e++){vector<O>keep;for(O o:opts[e]){int sum=Ct,aa[7];copy(ax,ax+7,aa);if(S+o.f-low[e]>f2||M+o.f-hi[e]<minF2||Pr+o.r-rr[e]>1)continue;
     for(int t:inc[e]){auto a=te[t];auto b=tri[t];int f=p[b[0]]+p[b[1]]+p[b[2]],r=0,k=0;for(int j=0;j<3;j++){int u=a[j];f+=u==e?o.f:low[u];r=max(r,u==e?o.r:rr[u]);if(u==e)k=j;}int z=minAfter(bkey(p[b[0]],p[b[1]],p[b[2]])+optkey(k,o.g,o.f),max(r,divceil9(f-21)));z=max(z,C[t]);sum+=z-C[t];for(int j:b)aa[j]+=z-C[t];}
     if(ownerSlack(p,R,sum,aa))keep.push_back(o);
   }if(keep.empty())return false;changed|=keep.size()!=opts[e].size();opts[e]=move(keep);}if(!changed)break;
  }return true;
 }
 bool run(){for(int j=0;j<21;j++){auto[a,b]=E[j];map<pair<int,int>,pair<int,int>>m;for(O o:tt.at({p[a],p[b]})){if(f6<gap&&o.g)continue;auto k=make_pair(o.g,o.f);auto it=m.find(k);if(it==m.end())m[k]={o.r,1<<o.z};else{it->second.first=min(it->second.first,o.r);it->second.second|=1<<o.z;}}if(m.empty())return false;fs[j]=rs[j]=999;gs[j]=-1;mf[j]=0;zm[j]=0;for(auto [k,opt]:m){auto[g,f]=k;auto[r,z]=opt;opts[j].push_back({r,g,f,z});zm[j]|=z;fs[j]=min(fs[j],f);rs[j]=min(rs[j],r);mf[j]=max(mf[j],f);gs[j]=(gs[j]==-1||gs[j]==g)?g:2;}sort(opts[j].begin(),opts[j].end(),[](O a,O b){return tie(a.f,a.r,a.g,a.z)<tie(b.f,b.r,b.g,b.z);});order[j]=j;}
  if(!rootShave()||!domainShave())return false;for(int j=0;j<21;j++){fs[j]=rs[j]=999;gs[j]=-1;mf[j]=zm[j]=0;for(O o:opts[j]){fs[j]=min(fs[j],o.f);rs[j]=min(rs[j],o.r);mf[j]=max(mf[j],o.f);zm[j]|=o.z;gs[j]=(gs[j]==-1||gs[j]==o.g)?o.g:2;}}
  stable_sort(order,order+21,[&](int a,int b){return make_pair(opts[a].size(),fs[a]-mf[a])<make_pair(opts[b].size(),fs[b]-mf[b]);});for(int j=0;j<21;j++){for(O o:opts[j]){assert((o.f-fs[j])%3==0);fm9[j]|=1<<(((o.f-fs[j])/3)%9);}assert(fm9[j]&1);}baseF=accumulate(fs,fs+21,0);for(auto [x,y]:targets)if(x>=baseF&&(x-baseF)%3==0){assert((x-baseF)/3<64);targetMask|=1ULL<<((x-baseF)/3);}if(!targetMask)return false;rem[21]=0;reachable[21][0]=1;reach3[21]=1;for(int k=20;k>=0;k--){int j=order[k];rem[k]=rem[k+1]+mf[j]-fs[j];for(O o:opts[j]){assert((o.f-fs[j])%3==0&&(o.f-fs[j])/3<64);reach3[k]|=reach3[k+1]<<((o.f-fs[j])/3);}}for(int t=0;t<35;t++){trkey[t]=bkey(p[tri[t][0]],p[tri[t][1]],p[tri[t][2]]);trsum[t]=0;for(int j:te[t])trsum[t]+=fs[j];for(int i:tri[t])trsum[t]+=p[i];}for(int o=0;o<7;o++){qi[o]=0;for(int k=0;k<15;k++)qi[o]+=pw[k]*gs[se[o][k]];res[o]=-s+p[o];if(modular){base[o]=100;for(int j=0;j<7;j++)if(j!=o)base[o]-=3*zcount(p[j]);}}
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)if(p[i]==p[j]){vector<Key>v;for(int k=0;k<21;k++){auto [a,b]=E[k];auto perm=[&](int u){return u==i?j:u==j?i:u;};a=perm(a);b=perm(b);if(a>b)swap(a,b);int h=Eidx[a][b];if(k<h)v.push_back({k,h});}sym.push_back(v);}
  RP=accumulate(rs,rs+21,0);for(int t=0;t<35;t++){L[t]=lower(t);RT+=L[t];for(int a:tri[t])Ax[a]+=L[t];}return dfs(0,baseF,targetMask);}
};
int main(int ac,char**av){assert(ac>5&&atoi(av[4])>=6&&atoi(av[5])<=7);int e=atoi(av[1]);if(ac>2)gap=atoi(av[2]);use_balanced=ac>3;assert(use_balanced);if(use_balanced){ifstream b("../scratch-cache/balanced-triple-patterns.txt");int a,c,d,f[3],g[3];while(b>>a>>c>>d>>f[0]>>g[0]>>f[1]>>g[1]>>f[2]>>g[2]){for(int m=0;m<8;m++){uint64_t k=bkey(a,c,d);for(int j=0;j<3;j++)if(m>>j&1)k+=optkey(j,g[j],f[j]);balanced.insert(k);}}cerr<<"balanced table projections "<<balanced.size()<<endl;FILE*fm=popen("gzip -dc ../scratch-cache/low-cost-triple-pair-marked-atlas.txt.gz","r");assert(fm);int r;unsigned long long k,m;while(fscanf(fm,"%d %llu %llu",&r,&k,&m)==3){auto it=marked.find(k);if(it==marked.end()){Mark a;for(auto&v:a)v.fill(-1);it=marked.emplace(k,a).first;}for(int q=0;q<8;q++){int b=-1;for(auto z=m;z;z&=z-1){int h=__builtin_ctzll(z),v=0;for(int i=0;i<3;i++)if(q>>i&1)v+=(h>>(4-2*i))&3;b=max(b,v);}it->second[r][q]=b;}}assert(pclose(fm)==0&&!marked.empty());cerr<<"marked triple atlas keys "<<marked.size()<<endl;}pw[14]=1;for(int i=13;i>=0;i--)pw[i]=3*pw[i+1];for(auto &a:Ttrace)a.fill(255);ifstream ft("../scratch-cache/trace-torus-cost.txt");for(int m=0;m<32768;m++){int k;ft>>k;assert(k==m);int n=0;for(int j=0;j<15;j++)if(m>>j&1)n+=pw[j];for(int j=0;j<9;j++){int x;ft>>x;Ttrace[n][j]=x;}}ifstream f("../scratch-cache/quadratic-torus-cost.txt");for(int m=0;m<32768;m++){int k,x,y,z;f>>k>>x>>y>>z;assert(k==m);int n=0;for(int j=0;j<15;j++)if(m>>j&1)n+=pw[j];T[n]={(uint8_t)x,(uint8_t)y,(uint8_t)z};}for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){Eidx[i][j]=E.size();E.emplace_back(i,j);}for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++){array<int,3>a={Eidx[i][j],Eidx[i][k],Eidx[j][k]};for(int v:a)inc[v].push_back(te.size());te.push_back(a);tri.push_back({i,j,k});}for(int o=0;o<7;o++)for(int j=0;j<21;j++){auto[a,b]=E[j];if(a==o||b==o)continue;links[j].push_back({o,pw[se[o].size()]});se[o].push_back(j);}
 Table Tt[5];for(int i=0;i<5;i++){ifstream q(i==1?"../scratch-cache/pair-marginal-no-low-tight-1.txt":"../scratch-cache/pair-marginal-zerozero-"+to_string(i)+".txt");int a,b,r,g,f,z;while(q>>a>>b>>r>>g>>f>>z)Tt[i][{a,b}].push_back({r,g,f,z});}
 for(int a=26;a<=38;a++)for(int b=26;b<=38;b++){int c=100-a-b;if(c<26||c>38)continue;int n=a*a+b*b+c*c-a*b-a*c-b*c;assert((n-1)%3==0);int p=(n-1)/3,d=max(0,a-33)+max(0,b-33)+max(0,c-33);auto it=demand.find(p);if(it==demand.end())demand[p]=d;else it->second=min(it->second,d);}int G=405*e-311430;for(int R=(ac>4?atoi(av[4]):0);R<=min(ac>5?atoi(av[5]):24,G/108);R++){auto &tt=Tt[R/5];set<int>Aset;for(auto &kv:tt){auto [a,b]=kv.first;Aset.insert(a);Aset.insert(b);}vector<int>A;for(int a:Aset)if(R>=15||zcount(a)!=-999)A.push_back(a);map<Key,array<int,4>>m;for(auto &kv:tt){int f=999,r=999,g=-1,z=0;for(O o:kv.second){f=min(f,o.f);r=min(r,o.r);g=(g==-1||g==o.g)?o.g:2;z|=1<<o.z;}m[kv.first]={f,r,g,z};}int F1hi=(735+9*R)/15,F1lo=max(0,(735+9*R-(G-108*R)/3+14)/15);uint64_t before=0,after=0,surv=0,nodes=0;array<int,7>p;
 function<void(int,int,int)>go=[&](int i,int at,int s){if(i<7){for(int j=at;j<(int)A.size();j++){int a=A[j];if(s+a*(7-i)>F1hi)break;if(s+a+(6-i)*A.back()<F1lo)continue;p[i]=a;go(i+1,j,s+a);}return;}if(s<F1lo||s>F1hi)return;
 int dem[7],ds=0,dm=0;for(int j=0;j<7;j++){auto it=demand.find(p[j]);if(it==demand.end())return;dem[j]=it->second;ds+=dem[j];dm=max(dm,dem[j]);}
 if(ds-dm>3*R)return;
 int capPair[21];for(int j=0;j<21;j++){auto[a,b]=E[j];int u=0,v=0;for(int i=0;i<7;i++)if(i!=a&&i!=b){u+=dem[i];v=max(v,dem[i]);}capPair[j]=(3*R-u+v)/10;if(3*R<u-v)return; if(R<=7)capPair[j]=min(1,capPair[j]);}
 int lo=0,rs=0,hi=(735+9*R-15*s)/5;int fmin[21],rmin[21],gs[21],zs[21];for(int j=0;j<21;j++){auto[a,b]=E[j];auto it=m.find({p[a],p[b]});if(it==m.end())return;auto v=it->second;if(v[1]>capPair[j])return;fmin[j]=v[0];rmin[j]=v[1];gs[j]=v[2];zs[j]=v[3];lo+=v[0];rs+=v[1];}if(lo>hi||5*rs>3*R||(R<=7&&rs>1))return;int rt=0,axis[7]={},lowerT[35];uint64_t keyT[35];for(int t=0;t<35;t++){int x=0,r=0;for(int i:tri[t])x+=p[i];for(int j:te[t])x+=fmin[j],r=max(r,rmin[j]);int v=max(r,divceil9(x-21));keyT[t]=bkey(p[tri[t][0]],p[tri[t][1]],p[tri[t][2]]);if(use_balanced)v=minAfter(keyT[t],v);lowerT[t]=v;rt+=v;for(int j:tri[t])axis[j]+=v;}if(!ownerSlack(p,R,rt,axis)||!markedPossible(p,R,rt,lowerT,keyT,0))return;int q=0;for(int o=0;o<7;o++){int n=0;for(int k=0;k<15;k++)n+=pw[k]*gs[se[o][k]];if(R<15){int m=1,b=100;for(int j:se[o]){m=sumset(m,zs[j]);if(m==7)break;}for(int j=0;j<7;j++)if(j!=o)b-=3*zcount(p[j]);q+=tracecost(n,-s+p[o],b,m);}else q+=cost(n,-s+p[o]);}vector<pair<int,int>>goals;uint64_t first=0,last=0;for(int f2=lo;f2<=hi;f2++){int f3=735+9*R-15*s-5*f2,rem=G-15*f2-8*f3-108*R;if(rem<0||rem%5)continue;int f6=rem/5;before++;if(f6<q||f6%3)continue;if(f6<gap){if(f6!=0&&(gap>=96||f6!=72))continue;bool ok=true;for(int a:p)ok&=a%3==p[0]%3;for(int j=0;j<21;j++){auto[a,b]=E[j];bool v=false;for(O o:tt.at({p[a],p[b]}))v|=o.g==0;ok&=v;}if(!ok)continue;}
 bool all5=all_of(p.begin(),p.end(),[](int a){return a==5;});if(all5&&f2==42&&(R==1||R==2||(R==0&&f6<294)||(R<5&&f6<96)))continue;after++;if(ac>6&&after<(uint64_t)atoi(av[6]))continue;if(ac>7&&after>(uint64_t)atoi(av[7]))continue;if(goals.empty())first=after;last=after;goals.push_back({f2,f6});}if(goals.empty())return;cerr<<"GROUP_START "<<R<<" "<<first<<".."<<last<<" nodes "<<nodes<<" p ";for(int a:p)cerr<<a<<",";cerr<<endl;
 Table cut;for(int j=0;j<21;j++){auto[a,b]=E[j];auto key=make_pair(p[a],p[b]);if(cut.count(key))continue;for(auto o:tt.at(key))if(o.r<=capPair[j])cut[key].push_back(o);}
 // Pair cap is a function of the outside marginal multiset, so equal
 // pair keys have identical caps. Earlier minimum check guarantees nonempty.
 Exact x(p,R,goals,cut);bool ok=x.run();nodes+=x.nodes;if(!ok){cerr<<"GROUP_DONE "<<R<<" "<<first<<".."<<last<<" no survivor nodes "<<nodes<<endl;return;}surv++;int f2=x.foundF2,f6=x.K+5*f2,f3=735+9*R-15*s-5*f2;cout<<"PAIR SURVIVOR GROUP "<<e<<" "<<R<<" (";for(int a:p)cout<<a<<",";cout<<") "<<f2<<" "<<f3<<" "<<f6<<" options ";for(O o:x.chosen)cout<<"("<<o.r<<","<<o.g<<","<<o.f<<","<<o.z<<") ";cout<<endl;};go(0,0,0);cout<<"E3 "<<e<<" R "<<R<<" before "<<before<<" after "<<after<<" survivor groups "<<surv<<" nodes "<<nodes<<" requested range "<<(ac>6?atoi(av[6]):1)<<".."<<(ac>7?atoi(av[7]):999999)<<endl;}}
