// General 6-coset nested certificate search. Choose the smallest catalog of
// 12-codes among certified capped projections; quotient translations; cache
// equal two-color candidate pools. All computations exact (cap => unknown).
#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using W=__uint128_t;int F[243][5],P[13][3],H[7][3],D[243][243];U G[63];W A2[126];uint64_t nodes,capnodes;bool capped;
int pc(W q){return __builtin_popcountll(U(q))+__builtin_popcountll(U(q>>64));}int low(W q){U a=q;return a?__builtin_ctzll(a):64+__builtin_ctzll(U(q>>64));}
int plus5(int a,int b){int z=0;for(int k=0;k<5;k++)z=z*3+(F[a][k]+F[b][k])%3;return z;}
vector<U>catalog;size_t catcap;
void en(U p,int need,U chosen){if(catalog.size()>catcap)return;if(!need){catalog.push_back(chosen);return;}if(__builtin_popcountll(p)<need)return;
 int V[63],C[63],n=0,c=0;U q=p;while(q){c++;U r=q;while(r){int i=__builtin_ctzll(r);U b=1ull<<i;r&=~b;q&=~b;r&=~G[i];V[n]=i;C[n++]=c;}}
 for(int j=n-1;j>=0;j--){if(C[j]<need)return;int i=V[j];U b=1ull<<i;en(p&G[i],need-1,chosen|b);if(catalog.size()>catcap)return;p&=~b;}
}
bool dfs(W p,int need){nodes++;if(nodes>capnodes){capped=true;return false;}if(!need)return true;if(pc(p)<need)return false;int V[126],C[126],n=0,c=0;W q=p;
 while(q){c++;W r=q;while(r){int i=low(r);W b=W(1)<<i;r&=~b;q&=~b;r&=~A2[i];V[n]=i;C[n++]=c;}}
 for(int j=n-1;j>=0;j--){if(C[j]<need)return false;int i=V[j];W b=W(1)<<i;if(dfs(p&A2[i],need-1))return true;if(capped)return false;p&=~b;}return false;
}
struct Hash{size_t operator()(W a)const{return hash<U>{}(U(a))^(hash<U>{}(U(a>>64))<<1);}};
struct Proj{array<int,5>ret;int a,b;vector<int>sy[27];vector<int>K;};
Proj proj(int a,int b){
 Proj p;p.a=a;p.b=b;int z=0;for(int j=0;j<7;j++)if(j!=a&&j!=b)p.ret[z++]=j;for(int i=0;i<243;i++){int x[3]={};for(int k=0;k<5;k++)for(int j=0;j<3;j++)x[j]+=F[i][k]*H[p.ret[k]][j];int d=9*(x[0]%3)+3*(x[1]%3)+x[2]%3;p.sy[d].push_back(i);if(!d)p.K.push_back(i);}for(auto&v:p.sy)assert(v.size()==9);return p;
}
vector<int>pool(const Proj&p,unsigned mask,int inner,int value){
 vector<int>V;for(int j=0;j<27;j++)if(mask>>j&1){int a=j/9,b=j/3%3,c=j%3;int d=9*((a-value*H[inner][0]+6)%3)+3*((b-value*H[inner][1]+6)%3)+(c-value*H[inner][2]+6)%3;V.insert(V.end(),p.sy[d].begin(),p.sy[d].end());}assert(V.size()==63);sort(V.begin(),V.end());return V;
}
vector<U>catalogue(const vector<int>&V,size_t c){
 for(int i=0;i<63;i++){G[i]=0;for(int j=0;j<63;j++)if(D[V[i]][V[j]]>=3)G[i]|=1ull<<j;}
 catalog.clear();catcap=c;en((1ull<<63)-1,12,0);return catalog;
}
vector<U>reps(const vector<int>&V,const Proj&p,const vector<U>&cat){
 int ix[243];fill(ix,ix+243,-1);for(int i=0;i<63;i++)ix[V[i]]=i;U map[9][63];assert(p.K.size()==9);
 for(int k=0;k<9;k++)for(int i=0;i<63;i++){int j=ix[plus5(V[i],p.K[k])];assert(j>=0);map[k][i]=1ull<<j;}
 unordered_set<U>seen;vector<U>R;for(U a:cat){if(seen.count(a))continue;R.push_back(a);for(int k=0;k<9;k++){U z=0;for(U q=a;q;q&=q-1)z|=map[k][low(q)];seen.insert(z);}}assert(seen.size()==cat.size());return R;
}
int extend(const Proj&p,unsigned mask,int inner,const vector<int>&V,const vector<U>&R,uint64_t &tot,uint64_t &uniq){
 auto B=pool(p,mask,inner,1),C=pool(p,mask,inner,2);vector<int>W0=B;W0.insert(W0.end(),C.begin(),C.end());assert(W0.size()==126);
 W good[63];for(int i=0;i<63;i++){good[i]=0;for(int j=0;j<126;j++)if(D[V[i]][W0[j]]>=2)good[i]|=W(1)<<j;}
 for(int i=0;i<126;i++){A2[i]=0;for(int j=0;j<126;j++)if(D[W0[i]][W0[j]]+(i/63!=j/63)>=3)A2[i]|=W(1)<<j;}
 unordered_set<W,Hash>seen;for(U a:R){W q=(W(1)<<126)-1;for(U z=a;z;z&=z-1)q&=good[low(z)];if(!seen.insert(q).second)continue;uniq++;nodes=0;capped=false;if(dfs(q,22)){tot+=nodes;return 10;}tot+=nodes;if(capped)return 0;}
 return 20;
}

// 9 cell occupancy cap for fixed 12-word anchor. All remaining cells
// filtered by cross distances. Exact independent clique maxima; sum.
int maxcell(vector<int> &V, U q){
 for(int i=0;i<63;i++){A2[i]=0;for(int j=0;j<63;j++)if(D[V[i]][V[j]]>=3)A2[i]|=W(1)<<j;}
 for(int k=12;k>=1;k--){nodes=0;capped=false;if(dfs(q,k))return k;assert(!capped);}
 return 0;
}
vector<int> cell(const Proj&p,unsigned mask,int x,int y){
 vector<int> V;for(int j=0;j<27;j++)if(mask>>j&1){int a=j/9,b=j/3%3,c=j%3;
 int d=9*((a-x*H[p.a][0]-y*H[p.b][0]+12)%3)+3*((b-x*H[p.a][1]-y*H[p.b][1]+12)%3)+(c-x*H[p.a][2]-y*H[p.b][2]+12)%3;V.insert(V.end(),p.sy[d].begin(),p.sy[d].end());}sort(V.begin(),V.end());assert(V.size()==63);return V;
}
bool feasible(int C[9], int i,int rem){
 if(i==9)return rem==0;
 if(rem<0)return false;int rest=0;for(int j=i;j<9;j++)rest+=C[j];if(rest<rem)return false;
 return true;
}

int paircap(const vector<int>&X,const vector<int>&Y,U q,U r,int d,int upper){
 for(int i=0;i<126;i++){A2[i]=0;for(int j=0;j<126;j++){int x=i<63?X[i]:Y[i-63],y=j<63?X[j]:Y[j-63];if(D[x][y]+(i/63!=j/63?d:0)>=3)A2[i]|=W(1)<<j;}}
 W p=W(q)|(W(r)<<63);for(int k=upper;k>=0;k--){nodes=0;capped=false;if(dfs(p,k))return k;if(capped)return k;}
 return 0;
}
int matchdp(int mask,int cap[8][8],int *memo){
 if(!mask)return 0; if(memo[mask]>=0)return memo[mask];int i=__builtin_ctz(mask),r=mask^(1<<i),best=999;
 for(int j=i+1;j<8;j++)if(r>>j&1)best=min(best,cap[i][j]+matchdp(r^(1<<j),cap,memo));return memo[mask]=best;
}
bool occ(int i,int rem,int c[8],int cap[8][8],int x[8]){
 if(i==8)return rem==0;
 int upper=c[i];for(int j=0;j<i;j++)upper=min(upper,cap[j][i]-x[j]);
 int rest=0;for(int j=i+1;j<8;j++)rest+=c[j];
 for(int v=upper;v>=max(0,rem-rest);v--){if(v>rem)continue;x[i]=v;if(occ(i+1,rem-v,c,cap,x))return true;}return false;
}

vector<U> cat9[9];
// target >=34 requires a 12-cell; check each possible location.
int caprow(vector<int>*V,U*Q,int *w,int upper) {
 for(int target=upper;target>=34;target--){
  for(int k=0;k<3;k++){int a=w[k],b=w[(k+1)%3],c=w[(k+2)%3];vector<U> good;
   for(U r:cat9[a])if((r&Q[a])==r)good.push_back(r);
   if(good.empty())continue;
   W allowed=W(Q[b])|(W(Q[c])<<63);W compat[63];
   for(int i=0;i<63;i++){compat[i]=0;for(int j=0;j<126;j++){int y=j<63?V[b][j]:V[c][j-63];if(D[V[a][i]][y]>=2)compat[i]|=W(1)<<j;}}
   for(int i=0;i<126;i++){A2[i]=0;for(int j=0;j<126;j++){int x=i<63?V[b][i]:V[c][i-63],y=j<63?V[b][j]:V[c][j-63];if(D[x][y]+(i/63!=j/63)>=3)A2[i]|=W(1)<<j;}}
   unordered_set<W,Hash>seen;
   for(U r:good){W p=allowed;for(U z=r;z;z&=z-1)p&=compat[low(z)];if(!seen.insert(p).second)continue;nodes=0;capped=false;if(dfs(p,target-12)||capped)return target;}
  }
 }
 return min(upper,33);
}

uint64_t nsol,ncalls,capcalls=50000000; bool unknown,live;
set<array<U,3>> seen;
vector<int> V9[9]; U baseQ[9]; int linecells[3]; int h0; unsigned mask0; U anchor0;
int capc(int i,U q,int upper){
 for(int x=0;x<63;x++){A2[x]=0;for(int y=0;y<63;y++)if(D[V9[i][x]][V9[i][y]]>=3)A2[x]|=W(1)<<y;}
 for(int t=upper;t>=1;t--){nodes=0;capped=false;if(dfs(q,t)||capped)return t;}return 0;
}
int match10(int mask,int cap[10][10],int *memo){
 if(!mask)return 0;if(memo[mask]>=0)return memo[mask];int i=__builtin_ctz(mask),r=mask^(1<<i),best=999;
 for(int j=i+1;j<10;j++)if(r>>j&1)best=min(best,cap[i][j]+match10(r^(1<<j),cap,memo));return memo[mask]=best;
}
void test(array<U,3> row){
 if(!seen.insert(row).second)return;
 ++nsol;U chosen[9]={};chosen[0]=anchor0;for(int k=0;k<3;k++)chosen[linecells[k]]|=row[k];
 int total=0,counts[9];U Q[9];for(int i=0;i<9;i++){counts[i]=__builtin_popcountll(chosen[i]);total+=counts[i];Q[i]=baseQ[i]&~chosen[i];}
 for(int i=0;i<9;i++)for(U z=chosen[i];z;z&=z-1){int v=V9[i][low(z)];for(int j=0;j<9;j++){int d=(i/3!=j/3)+(i%3!=j%3);for(U q=Q[j];q;q&=q-1){int k=low(q);if(D[v][V9[j][k]]+d<3)Q[j]&=~(U(1)<<k);}}}
 int loose=total;for(int i=0;i<9;i++)loose+=min(12-counts[i],__builtin_popcountll(Q[i]));if(loose<100)return;
 // Keep enumeration graph intact: capc uses A2, so save and restore.
 W old[126];copy(A2,A2+126,old);
 int upper=total,ci[9];for(int i=0;i<9;i++){ci[i]=capc(i,Q[i],min(12-counts[i],__builtin_popcountll(Q[i])));upper+=ci[i];}
 if(upper>=100){int cap[10][10]={};for(int i=0;i<9;i++){cap[i][9]=ci[i];for(int j=i+1;j<9;j++){int d=(i/3!=j/3)+(i%3!=j%3);cap[i][j]=ci[i]&&ci[j]?paircap(V9[i],V9[j],Q[i],Q[j],d,ci[i]+ci[j]):ci[i]+ci[j];}}int memo[1024];fill(memo,memo+1024,-1);upper=min(upper,total+match10(1023,cap,memo));}
 copy(old,old+126,A2);
 if(upper>=100){live=true;cout<<"row survivor "<<h0<<" "<<mask0<<" "<<anchor0<<" upper "<<upper;for(U r:row)cout<<" "<<r;cout<<endl;}
}
void enum2(W p,int need,W ch,int k,U r){
 if(++ncalls>capcalls){unknown=true;return;}if(!need){array<U,3>row{};row[k]=r;row[(k+1)%3]=U(ch)&((1ull<<63)-1);row[(k+2)%3]=U(ch>>63);test(row);return;}if(pc(p)<need)return;
 int V[126],C[126],n=0,c=0;W q=p;while(q){c++;W a=q;while(a){int i=low(a);W b=W(1)<<i;a&=~b;q&=~b;a&=~A2[i];V[n]=i;C[n++]=c;}}
 for(int j=n-1;j>=0;j--){if(C[j]<need)return;int i=V[j];W b=W(1)<<i;enum2(p&A2[i],need-1,ch|b,k,r);if(unknown||live)return;p&=~b;}
}
bool checkline(int *w){
 copy(w,w+3,linecells);seen.clear();nsol=ncalls=0;unknown=live=false;
 for(int k=0;k<3;k++){int a=w[k],b=w[(k+1)%3],c=w[(k+2)%3];vector<U>good;
  for(U r:cat9[a])if((r&baseQ[a])==r&&(a!=0||r==anchor0))good.push_back(r);
  if(good.empty())continue;
  W allowed=W(baseQ[b])|(W(baseQ[c])<<63),compat[63];
  for(int i=0;i<63;i++){compat[i]=0;for(int j=0;j<126;j++){int y=j<63?V9[b][j]:V9[c][j-63];if(D[V9[a][i]][y]>=2)compat[i]|=W(1)<<j;}}
  for(int i=0;i<126;i++){A2[i]=0;for(int j=0;j<126;j++){int x=i<63?V9[b][i]:V9[c][i-63],y=j<63?V9[b][j]:V9[c][j-63];if(D[x][y]+(i/63!=j/63)>=3)A2[i]|=W(1)<<j;}}
  for(U r:good){W p=allowed;for(U z=r;z;z&=z-1)p&=compat[low(z)];W start=0;if(b==0)start=W(anchor0);if(c==0)start=W(anchor0)<<63;bool okay=(p&start)==start;if(!okay)continue;for(W z=start;z;){int i=low(z);z&=~(W(1)<<i);p&=A2[i];}enum2(p,22-pc(start),start,k,r);if(unknown||live)break;}
  if(unknown||live)break;
 }
 cerr<<h0<<" "<<mask0<<" "<<anchor0<<" line "<<w[0]<<","<<w[1]<<","<<w[2]<<" row34 catalogs "<<nsol<<" nodes "<<ncalls<<" live "<<live<<" unknown "<<unknown<<endl;
 return !live&&!unknown;
}
int main(int argc,char**argv){
 for(int i=0;i<243;i++){int z=i;for(int k=4;k>=0;k--)F[i][k]=z%3,z/=3;}
 int nP=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++){if(!a&&!b&&!c)continue;int f=a?a:b?b:c;if(f!=1)continue;P[nP][0]=a;P[nP][1]=b;P[nP++][2]=c;}assert(nP==13);for(int a=0;a<243;a++)for(int b=0;b<243;b++)for(int k=0;k<5;k++)D[a][b]+=F[a][k]!=F[b][k];
 capnodes=1000000;ifstream in(argv[1]),selected(argv[2]);string tag,line;int h,a,b;unsigned mask;U anchor;int C[9];map<tuple<int,unsigned,int,int,U>,array<int,6>> keep;
 while(getline(selected,line)){istringstream ss(line);ss>>tag>>h>>mask>>a>>b>>anchor;auto &r=keep[{h,mask,a,b,anchor}];for(int&i:r)ss>>i;}
 int last[4]={-1,-1,-1,-1};
 while(in>>tag>>h>>mask>>a>>b>>anchor){assert(tag=="anchor");for(int&i:C)in>>i;baseQ[0]=anchor;for(int i=1;i<9;i++)in>>baseQ[i];
 auto it=keep.find({h,mask,a,b,anchor});if(it==keep.end())continue;auto row=it->second;
 if(last[0]!=h||last[1]!=int(mask)||last[2]!=a||last[3]!=b){int cols[7]={0,1,2,3,4,5,h==0?6:7};for(int i=0;i<7;i++)for(int k=0;k<3;k++)H[i][k]=P[cols[i]][k];auto p=proj(a,b);for(int x=0;x<3;x++)for(int y=0;y<3;y++){int c=3*x+y;V9[c]=cell(p,mask,x,y);cat9[c]=catalogue(V9[c],100000);assert(cat9[c].size()<=100000);}last[0]=h;last[1]=mask;last[2]=a;last[3]=b;}
 h0=h;mask0=mask;anchor0=anchor;
 int dir=0,n0=0,n1=0;for(int i=0;i<3;i++){n0+=row[i]>=34;n1+=row[i+3]>=34;}if(n1<n0)dir=1;
 bool closed=true;for(int v=0;v<3;v++)if(row[3*dir+v]>=34){int w[3];for(int i=0;i<3;i++)w[i]=dir?i*3+v:v*3+i;if(!checkline(w)){closed=false;break;}}
 cout<<"anchor result "<<h<<" "<<mask<<" "<<a<<" "<<b<<" "<<anchor<<" closed "<<closed<<endl;
 }
}
