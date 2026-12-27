#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,2>;
void sb(M&m,int x){m[x>>6]|=1ULL<<(x&63);}bool get(M m,int x){return m[x>>6]>>(x&63)&1;}int pc(M m){return __builtin_popcountll(m[0])+__builtin_popcountll(m[1]);}
M inter(M a,M b){return {a[0]&b[0],a[1]&b[1]};}int first(M m){return m[0]?__builtin_ctzll(m[0]):m[1]?64+__builtin_ctzll(m[1]):-1;}
void remove(M&m,int x){m[x>>6]&=~(1ULL<<(x&63));}
void wht(int*a){for(int s=1;s<64;s*=2)for(int i=0;i<64;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
M adj[128];long long nodes;bool clique(M C,int n){nodes++;if(n==0)return true;if(pc(C)<n)return false;while(pc(C)>=n){int x=first(C);remove(C,x);if(clique(inter(C,adj[x]),n-1))return true;}return false;}
vector<int>realize(vector<int>C,int z){C.erase(C.begin(),C.begin()+z);int m=C.size();unsigned r[6]={};for(int i=0;i<6;i++)for(int j=0;j<m;j++)if(C[j]>>i&1)r[i]|=1u<<j;
 int pivot[6],k=0;for(int j=0;j<m;j++){int a=k;while(a<6&&!(r[a]>>j&1))a++;if(a==6)continue;swap(r[a],r[k]);for(int i=0;i<6;i++)if(i!=k&&(r[i]>>j&1))r[i]^=r[k];pivot[k++]=j;if(k==6)break;}assert(k==6);
 vector<unsigned>dual;for(int j=0;j<m;j++)if(find(pivot,pivot+6,j)==pivot+6){unsigned a=1u<<j;for(int i=0;i<6;i++)if(r[i]>>j&1)a|=1u<<pivot[i];dual.push_back(a);}
 vector<int>T(m);for(int j=0;j<m;j++)for(int i=0;i<(int)dual.size()-1;i++)T[j]|=((dual[i]>>j)&1)<<i;int t=T.back();for(int&x:T)x^=t;sort(T.begin(),T.end());assert(unique(T.begin(),T.end())==T.end());return T;}
int rt[128];vector<int>path;set<M>E,Q;long long en;bool caphit;const long long CAP=10000000;
M canon(vector<int>v){M best{~0ULL,~0ULL};for(int x:v){M m{};for(int y:v)sb(m,x^y);best=min(best,m);}return best;}
void enum7(M C,int n){
 if(++en>CAP){caphit=true;return;}
 if(!n){for(int x=1;x<128;x++){if(find(path.begin(),path.end(),x)!=path.end())continue;int r=0;for(int p:path){r+=rt[x^p];if(r>1)break;}if(r<=1){path.push_back(x);M m=canon(path);Q.insert(m);if(!r)E.insert(m);path.pop_back();}}return;}
 if(pc(C)<n)return;while(pc(C)>=n){int x=first(C);remove(C,x);path.push_back(x);enum7(inter(C,adj[x]),n-1);path.pop_back();if(caphit)return;}
}
vector<int>elts(M a){vector<int>R;for(int i=0;i<2;i++)for(U z=a[i];z;z&=z-1)R.push_back(64*i+__builtin_ctzll(z));return R;}
int maxcross(const set<M>&A,const set<M>&B){int m=0;vector<vector<int>>R;for(M q:B)R.push_back(elts(q));for(M p:A){auto a=elts(p);for(auto&b:R){M d{};for(int x:a)for(int y:b)sb(d,x^y);m=max(m,pc(d));if(m==64)return m;}}return m;}
U perm(U a,int v){if(v&1)a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);if(v&2)a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);if(v&4)a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);if(v&8)a=((a&0x00ff00ff00ff00ffULL)<<8)|((a>>8)&0x00ff00ff00ff00ffULL);if(v&16)a=((a&0x0000ffff0000ffffULL)<<16)|((a>>16)&0x0000ffff0000ffffULL);if(v&32)a=(a<<32)|(a>>32);return a;}
M shift(M a,int v){return {perm(a[v>>6],v&63),perm(a[(v>>6)^1],v&63)};}
M sxor(M a,M b){return {a[0]^b[0],a[1]^b[1]};}
M sunion(M a,M b){return {a[0]|b[0],a[1]|b[1]};}
void fw(int*a,int N){for(int s=1;s<N;s*=2)for(int i=0;i<N;i+=2*s)for(int j=0;j<s;j++){int x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y;}}
int cross(M a,M b){M r{};for(int x:elts(a))r=sunion(r,shift(b,x));return pc(r);}
struct Pack {M p,C;array<M,6>prof{};};
int main(){unordered_map<int,int> flags;{ifstream in("a50-rank9-repeat3-profile.log");string l;while(getline(in,l)){istringstream ss(l);int id,g,m,a,b;string z;ss>>id>>z>>g>>z>>m>>z>>a>>b;if(ss&&b)flags[id]=1+2*a;}}ifstream f("a50-rank9-repeat3-shapes.in");int id,q,off;long long total=0,cap=0,closed=0,tri=0,pairs=0;auto t=chrono::steady_clock::now();while(f>>id>>q>>off){vector<int>T(16-q);for(int&x:T)f>>x;assert(q==3);if(!flags.count(id))continue;
 fill(rt,rt+128,0);for(int i=0;i<13;i++)for(int j=0;j<i;j++)rt[T[i]^T[j]]++;
 for(int x=0;x<128;x++){adj[x]={};for(int y=0;y<128;y++)if(x!=y&&!rt[x^y])sb(adj[x],y);}
 E.clear();Q.clear();en=0;caphit=false;path={0};enum7(adj[0],6);
 if(caphit){cout<<id<<" CAP "<<en<<endl;cap++;continue;}
 if(Q.empty()){cout<<id<<" groups 0 live 0 0"<<endl;closed++;tri++;total++;continue;}
 int N=128,F[128];int pivot=-1;if(off){int b=31-__builtin_clz(off);pivot=b;N=64;for(int x=0;x<128;x++){int y=(x>>b&1)?x^off:x;F[x]=((y>>(b+1))<<b)|(y&((1<<b)-1));}}else iota(F,F+128,0);
 int tt[128]={};for(int x:T)tt[F[x]]++;tt[0]--;fw(tt,N);vector<int>strong;for(int u=1;u<N;u++)if(abs(tt[u])>=4)strong.push_back(u);
 M phase[128]={};for(int d=0;d<N;d++)for(int i=0;i<(int)strong.size();i++)if(__builtin_parity(d&strong[i]))sb(phase[d],i);
 unordered_map<string,vector<Pack>>groups;long long maxg=0;
 for(M p:Q){auto A=elts(p);int v[128]={},c[128]={};for(int x:A){v[F[x]]++;c[F[x]]--;for(int y:T)c[F[x^y]]++;}fw(v,N);
 string key;M nz{},sg{};for(int i=0;i<(int)strong.size();i++){int w=v[strong[i]];key.push_back(abs(w));if(w){sb(nz,i);if(w>0)sb(sg,i);}}
 M mn{~0ULL,~0ULL};int b=0;for(int d=0;d<N;d++){M u=sxor(sg,inter(nz,phase[d]));if(u<mn){mn=u;b=d;}}
 for(U m:mn)for(int i=0;i<8;i++)key.push_back((m>>(8*i))&255);
 auto lift=[&](int x){return pivot<0?x:((x&~((1<<pivot)-1))<<1)|(x&((1<<pivot)-1));};M pp=shift(p,lift(b)),tm{};for(int x:T)sb(tm,x);M cover{};for(int x:elts(pp))cover=sunion(cover,shift(tm,x));Pack z{pp,{~cover[0],~cover[1]}, {}};for(int x=0;x<N;x++){int h=c[x]+2;assert(h>=0&&h<=6);for(int j=0;j<h;j++)sb(z.prof[j],x^b);}
 groups[key].push_back(z);
 }
 bool ok=false,triangle=false;long long pairpass=0,triples=0;
 for(auto &[key,R]:groups){int sz=R.size();maxg=max(maxg,(long long)sz);if(sz<2)continue;
 M nz{};for(int i=0;i<(int)strong.size();i++)if(key[i])sb(nz,i);vector<int>st;auto lift=[&](int x){return pivot<0?x:((x&~((1<<pivot)-1))<<1)|(x&((1<<pivot)-1));};
 for(int d=0;d<N;d++)if(pc(inter(nz,phase[d]))==0)st.push_back(d);
 auto shifts=[&](int i,int j,int mincross,int pairdir){
  vector<int>out;if(i==j||cross(R[i].p,R[j].p)<mincross)return out;
  for(int d:st){int loss=0;for(int k=0;k<6;k++){loss+=pc(sxor(R[i].prof[k],shift(R[j].prof[k],d)));if(loss>4)break;}if(loss>4)continue;
   for(int s:{lift(d),lift(d)^off}){M pi=R[i].p,pj=shift(R[j].p,s),ci=R[i].C,cj=shift(R[j].C,s);int w=pairdir==3?off:0;
    
    int li=pc(ci)-16,lj=pc(cj)-16;
    if(li+8-pc(inter(ci,shift(pj,w)))>2||lj+8-pc(inter(cj,shift(pi,w)))>2)continue;
    out.push_back(s);if(!off)break;
   }
  }return out;
 };
 if(!ok)for(int i=0;i<sz&&!ok;i++)for(int j=0;j<i&&!ok;j++)for(int s:shifts(i,j,33,1)){
  M ci=R[i].C,cj=shift(R[j].C,s),p=R[i].p,q=shift(R[j].p,s);
  M r1={ci[0]&~q[0],ci[1]&~q[1]},r2={cj[0]&~p[0],cj[1]&~p[1]};
  if(pc(sunion(r1,shift(r2,off)))<=18){ok=true;pairpass++;break;}
 }
 if((flags[id]&2)&&!triangle)for(int i=0;i<sz&&!triangle;i++){
  // P1 fixed, P2 and P3 relative to P1. Pair dirs 3 (shift off) and2 (shift0).
  vector<pair<int,int>>A;vector<M>B(sz);for(int j=i+1;j<sz;j++){for(int s:shifts(i,j,34,3))A.push_back({j,s});for(int s:shifts(i,j,34,2))sb(B[j],s);}
  for(auto [j,s]:A)for(int k=j+1;k<sz&&!triangle;k++){if(!pc(B[k]))continue;for(int rel:shifts(j,k,34,1)){int t=s^rel;if(!get(B[k],t))continue;
   M P1=R[i].p,P2=shift(R[j].p,s),P3=shift(R[k].p,t),C1=R[i].C,C2=shift(R[j].C,s),C3=shift(R[k].C,t);
   // Need each nonextra local cell covered by its T0 pack, the other two shifted packs, and same extra A10 (shifted if y3).
   M V1=sunion(shift(P2,off),P3),V2=sunion(shift(P1,off),P3),V3=sunion(P1,P2);
   // y1 neighbours y2 diff3 off, y3 diff2 zero. y2 neighbours y1 diff3 off, y3 diff1 zero.
   M H1={C1[0]&~V1[0],C1[1]&~V1[1]},H2={C2[0]&~V2[0],C2[1]&~V2[1]},H3={C3[0]&~V3[0],C3[1]&~V3[1]};
   if(pc(sunion(sunion(H1,H2),shift(H3,off)))<=10){triangle=true;triples++;break;}
  }}
 }
 if(ok&&(!(flags[id]&2)||triangle))break;
 }

 total++;closed+=!ok;tri+=!triangle;cout<<id<<" groups "<<groups.size()<<" maxg "<<maxg<<" live "<<triangle<<" "<<ok<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }cerr<<"total "<<total<<" cap "<<cap<<" allno "<<closed<<" triangle-no "<<tri<<" pairs "<<pairs<<endl;}
