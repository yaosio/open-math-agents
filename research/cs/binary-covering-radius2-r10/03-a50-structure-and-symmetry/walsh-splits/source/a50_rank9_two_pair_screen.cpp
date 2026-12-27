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
M sh(M a,int v){M r{};for(int i=0;i<2;i++)for(U z=a[i];z;z&=z-1)sb(r,(64*i+__builtin_ctzll(z))^v);return r;}
M un(M a,M b){return {a[0]|b[0],a[1]|b[1]};}M sub(M a,M b){return {a[0]&~b[0],a[1]&~b[1]};}M neg(M a){return {~a[0],~a[1]};}
M sum(M a,M b){M r{};for(int x:elts(a))r=un(r,sh(b,x));return r;}
int packloss(M a){auto v=elts(a);int s=0;for(int i=0;i<(int)v.size();i++)for(int j=0;j<i;j++)s+=rt[v[i]^v[j]];return s;}
U perm(U a,int v){if(v&1)a=((a&0x5555555555555555ULL)<<1)|((a>>1)&0x5555555555555555ULL);if(v&2)a=((a&0x3333333333333333ULL)<<2)|((a>>2)&0x3333333333333333ULL);if(v&4)a=((a&0x0f0f0f0f0f0f0f0fULL)<<4)|((a>>4)&0x0f0f0f0f0f0f0f0fULL);if(v&8)a=((a&0x00ff00ff00ff00ffULL)<<8)|((a>>8)&0x00ff00ff00ff00ffULL);if(v&16)a=((a&0x0000ffff0000ffffULL)<<16)|((a>>16)&0x0000ffff0000ffffULL);if(v&32)a=(a<<32)|(a>>32);return a;}
M fastsh(M a,int v){return {perm(a[v>>6],v&63),perm(a[(v>>6)^1],v&63)};}
M fastsum(M a,M b){M r{};for(int x:elts(a))r=un(r,fastsh(b,x));return r;}
struct Pack{M P,C;U p,tauP;int loss;};
int main(){unordered_map<int,vector<int>>flag;{ifstream f("a50-rank9-pairblock-parity.log");string l;while(getline(f,l)){istringstream in(l);int id,n1,ap;string s;in>>id>>s>>n1>>s>>ap>>s;if(n1!=2)continue;vector<int>r(3);for(int&i:r)in>>i;if(*max_element(r.begin(),r.end()))flag[id]=r;}}
 ifstream in("a50-rank9-pairblock-shapes.in");int id,n1,d1,d2,total=0;long long tests=0;int hh[4]={};auto now=chrono::steady_clock::now();while(in>>id>>n1>>d1>>d2){vector<int>T(14-n1);for(int&x:T)in>>x;if(n1!=2||!flag.count(id))continue;
 fill(rt,rt+128,0);M tm{};for(int i=0;i<12;i++){sb(tm,T[i]);for(int j=0;j<i;j++)rt[T[i]^T[j]]++;}
 for(int x=0;x<128;x++){adj[x]={};for(int y=0;y<128;y++)if(x!=y&&!rt[x^y])sb(adj[x],y);}
 E.clear();Q.clear();en=0;caphit=false;path={0};enum7(adj[0],6);if(caphit){cout<<id<<" CAP "<<en<<endl;continue;}
 vector<int>H{0,d1};if(d2!=d1){H.push_back(d2);H.push_back(d1^d2);}int F[128],N=0;map<int,int>ix;vector<int>rep;
 for(int x=0;x<128;x++){int a=127;for(int y:H)a=min(a,x^y);if(!ix.count(a)){ix[a]=N++;rep.push_back(a);}F[x]=ix[a];}
 U tau=0;for(int x:T)tau^=1ULL<<F[x];bool aper=true;for(int g=1;g<N;g++)if(perm(tau,g)==tau)aper=false;
 struct Pack{M p,c,sp1,sp2;int par,loss;};vector<Pack>A;
 for(M p:Q){U P=0;for(int x:elts(p))P^=perm(tau,F[x]);int wt=__builtin_popcountll(P);if(wt>(aper?0:2))continue;M C=neg(fastsum(p,tm));A.push_back({p,C,un(p,fastsh(p,d1)),un(p,fastsh(p,d2)),wt,pc(C)-32});}
 auto fl=flag[id];bool live[4]={false,false,false,bool(fl[2])};
 // Same extras: exact diagonal P; its 32-point hole set partitions into a d1 and d2 periodic spread of size16.
 if(fl[0])for(auto&p:A)if(!p.loss&&!p.par){
  bool possible=true;int fixed[2]={},fulls=0;
  for(int x:rep){int v=0,n=0;for(int j=0;j<(int)H.size();j++)if(get(p.c,x^H[j])){v|=1<<j;n++;}
   if(n&1){possible=false;break;}if(n==0)continue;
   if(H.size()==2){if(n!=2){possible=false;break;}fulls++;continue;}
   if(n==4){fulls++;continue;}
   if(n!=2){possible=false;break;}int a=__builtin_ctz(v),b=__builtin_ctz(v&(v-1)),d=H[a]^H[b];
   if(d==d1)fixed[0]+=2;else if(d==d2)fixed[1]+=2;else{possible=false;break;}
  }
  if(!possible)continue;
  if(H.size()==4&&(fixed[0]>16||fixed[1]>16||(16-fixed[0])%4||(16-fixed[1])%4))continue;
  live[0]=true;break;
 }
 // Adjacent extras along one or the other pair: exact relative shifts with both near-coverage and d_other closure.
 if(fl[1])for(int which=0;which<2;which++){
  int a=which?d2:d1,b=which?d1:d2;
  for(auto&p:A){M pp=which?p.sp2:p.sp1;if(pc(pp)<14)continue;
   for(auto&q:A){if(q.p<p.p||pc(fastsum(p.p,q.p))<23)continue;M qq=which?q.sp2:q.sp1;if(pc(qq)<14)continue;
    for(int s=0;s<128;s++){M Qs=fastsh(qq,s),C2=fastsh(q.c,s);if(pc(inter(p.c,Qs))<pc(p.c)-18||pc(inter(C2,pp))<pc(C2)-18)continue;
     M h1=sub(p.c,Qs),h2=sub(C2,pp);tests++;
     if(pc(un(h1,fastsh(h1,b)))<=18&&pc(un(h2,fastsh(h2,b)))<=18){live[1+which]=true;break;}
    }if(live[1+which])break;
   }if(live[1+which])break;
  }
 }
 total++;for(int i=0;i<4;i++)hh[i]+=!live[i];cout<<id<<" packs "<<A.size()<<" live";for(bool x:live)cout<<" "<<x;cout<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }cerr<<"total "<<total<<" place no";for(int i:hh)cerr<<" "<<i;cerr<<" tests "<<tests<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;}
