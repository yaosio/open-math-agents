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
M sumset(M a,M b){M r{};for(int x:elts(a))r=un(r,sh(b,x));return r;}
M neg(M a){return {~a[0],~a[1]};}M sub(M a,M b){return {a[0]&~b[0],a[1]&~b[1]};}bool full(M a){return a[0]==~0ULL&&a[1]==~0ULL;}
long long pairtests,dptests,finals;int minA[16][16];vector<int>optsA[16][16];
void setupA(){int M=1<<H.size(),j1=find(H.begin(),H.end(),d1)-H.begin(),j2=find(H.begin(),H.end(),d2)-H.begin();
 auto spread=[&](int a,int j){int r=a;for(int i=0;i<(int)H.size();i++)if(a>>i&1)r|=1<<(i^j);return r;};
 for(int c=0;c<M;c++)for(int f=0;f<M;f++){minA[c][f]=99;optsA[c][f].clear();for(int a=0;a<M;a++)if(!(c&~spread(a,j1))&&!(f&~spread(a,j2))){minA[c][f]=min(minA[c][f],__builtin_popcount(a));optsA[c][f].push_back(a);}}
}
bool same_test(vector<int>const&T,int N){
 if(out.empty())return false;
 M tm{},TD{};for(int x:T){sb(tm,x);for(int y:T)sb(TD,x^y);}sb(TD,d1);sb(TD,d2);
 M t1=un(tm,sh(tm,d1)),t2=un(tm,sh(tm,d2)),t3{1,0};sb(t3,d1);sb(t3,d2);sb(t3,d1^d2);
 setupA();
 map<M,vector<M>>Rmap;vector<pair<M,M>>Qv;
 for(M P:out){M D1=un(P,sh(P,d1)),D2=un(P,sh(P,d2));if(pc(D2)==16)Qv.push_back({P,D2});if(pc(D1)==16){M sp=canon(D1);for(int s:elts(D1))if(sh(D1,s)==sp)Rmap[sp].push_back(sh(P,s));}}
 for(auto &[k,V]:Rmap){sort(V.begin(),V.end());V.erase(unique(V.begin(),V.end()),V.end());}
 for(M P:out){M PC=neg(sumset(tm,P));if(pc(PC)!=32)continue;
  // Good diagonal cell: T0+P exact and its complementary 32 points are covered by two disjoint spreads.
  U par=0;for(int x:elts(P))par^=parity[x];if(par)continue;
  M PD1=un(P,sh(P,d1)),PD2=un(P,sh(P,d2));if(pc(PD1)<12||pc(PD2)<12)continue; // neighbouring slack4
  for(auto [Q,QD]:Qv){
   M shifts{~0ULL,~0ULL};for(int x:elts(QD)){shifts=inter(shifts,sh(PC,x));if(!pc(shifts))break;}
   for(int s:elts(shifts)){M Qs=sh(Q,s),D2=sh(QD,s),RD=sub(PC,D2);if(sh(RD,d1)!=RD)continue;M k=canon(RD);auto it=Rmap.find(k);if(it==Rmap.end())continue;
    int shift0=0;for(int x:elts(RD))if(sh(RD,x)==k){shift0=x;break;}
    for(M R0:it->second){M R=sh(R0,shift0);pairtests++;
     M m1=un(t1,sumset(P,R)),m2=un(t2,sumset(P,Qs)),m3=un(t3,sumset(Qs,R));
     if(pc(m1)+80<128||pc(m2)+80<128||pc(m3)+80<128)continue;
     M known0=TD;for(M X:{P,Qs,R})known0=un(known0,sumset(X,X));if(pc(known0)+45<128)continue;
     M H1=neg(un(sumset(tm,Qs),PD2)),H2=neg(un(sumset(tm,R),PD1));
     int cost=0;vector<pair<int,int>>pat;for(int x:rep){int c=0,f=0;for(int j=0;j<(int)H.size();j++){if(get(H1,x^H[j]))c|=1<<j;if(get(H2,x^H[j]))f|=1<<j;}cost+=minA[c][f];if(cost>10)break;pat.push_back({c,f});}
     if(cost>10)continue;dptests++;
     vector<int>suffix(N+1);for(int i=N-1;i>=0;i--)suffix[i]=suffix[i+1]+minA[pat[i].first][pat[i].second];
     bool found=false,cap=false;function<void(int,int,M)>dfs=[&](int i,int rem,M A){if(found||cap||rem<suffix[i])return;if(i==N){if(rem)return;if(++finals>1000000){cap=true;return;}
       if(!full(un(un(sumset(tm,A),un(Qs,sh(Qs,d1))),un(R,sh(R,d2)))))return;
       if(!full(un(m1,sumset(A,Qs)))||!full(un(m2,sumset(A,R)))||!full(un(m3,sumset(A,P)))||!full(un(known0,sumset(A,A))))return;
       found=true;return;}
      for(int z:optsA[pat[i].first][pat[i].second]){int n=__builtin_popcount(z);if(n>rem)continue;M B=A;for(int j=0;j<(int)H.size();j++)if(z>>j&1)sb(B,rep[i]^H[j]);dfs(i+1,rem-n,B);if(found||cap)return;}
     };dfs(0,10,{});if(found||cap)return true;
    }
   }
  }
 }
 return false;
}
int main(int argc,char**argv){int cap=argc>1?atoi(argv[1]):999999;unordered_set<int>live;{ifstream f("a50-rank9-two-pair-screen.log");string l;while(getline(f,l)){istringstream in(l);int id,np,a,b,c,d;string s;in>>id>>s>>np>>s>>a>>b>>c>>d;if(in&&a&&id==745)live.insert(id);}}
 ifstream in("a50-rank9-pairblock-shapes.in");int id,n1,total=0;long long work=0;int closed=0,caps=0;auto now=chrono::steady_clock::now();while(in>>id>>n1>>d1>>d2){vector<int>T(14-n1);for(int&x:T)in>>x;if(n1!=2||!live.count(id))continue;
 H={0,d1};if(d2!=d1){H.push_back(d2);H.push_back(d1^d2);}map<int,int>ix;rep.clear();int N=0;for(int x=0;x<128;x++){int a=127;for(int y:H)a=min(a,x^y);if(!ix.count(a)){ix[a]=N++;rep.push_back(a);}pro[x]=ix[a];}
 fill(rr,rr+128,0);for(int i=0;i<12;i++)for(int j=0;j<i;j++)rr[T[i]^T[j]]++;
 for(int x=0;x<128;x++){TM[x]={};parity[x]=0;for(int y:T){sb(TM[x],x^y);parity[x]^=1ULL<<pro[x^y];}
  for(int k=0;k<3;k++){adj[k][x]={};for(int y=0;y<128;y++)if(x!=y&&rr[x^y]<=k)sb(adj[k][x],y);}}
 U tau=0;for(int x:T)tau^=1ULL<<pro[x];aper=true;for(int d=1;d<N;d++)if(perm(tau,d)==tau)aper=false;
 has4=true;if(aper){has4=false;unordered_set<U>seen;for(int a=0;a<N&&!has4;a++)for(int b=0;b<a;b++)if(!seen.insert(perm(tau,a)^perm(tau,b)).second){has4=true;break;}}
 nodes=leaves=parpass=compass=0;caphit=false;out.clear();comps();work+=nodes;pairtests=dptests=finals=0;bool possible=caphit||same_test(T,N);
 if(caphit)caps++;else if(!possible)closed++;
 cout<<id<<" "<<(caphit?"CAP":!possible?"NO":"LIVE")<<" sets "<<out.size()<<" nodes "<<nodes<<" leaves "<<leaves<<" parity "<<parpass<<" complement "<<compass<<" pair "<<pairtests<<" dp "<<dptests<<" finals "<<finals<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 if(++total>=cap)break;
 }
 cerr<<"total "<<total<<" closed "<<closed<<" cap "<<caps<<" nodes "<<work<<endl;
}
