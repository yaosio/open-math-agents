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
U perm(U x,int t){if(t&1)x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);if(t&2)x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);if(t&4)x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);if(t&8)x=((x&0x00ff00ff00ff00ffULL)<<8)|((x>>8)&0x00ff00ff00ff00ffULL);if(t&16)x=((x&0x0000ffff0000ffffULL)<<16)|((x>>16)&0x0000ffff0000ffffULL);if(t&32)x=(x<<32)|(x>>32);return x;}
M sh(M a,int v){return {perm(a[v>>6],v&63),perm(a[(v>>6)^1],v&63)};}
M un(M a,M b){return {a[0]|b[0],a[1]|b[1]};}M sub(M a,M b){return {a[0]&~b[0],a[1]&~b[1]};}M neg(M a){return {~a[0],~a[1]};}
M sum(M a,M b){M r{};for(int x:elts(a))r=un(r,sh(b,x));return r;}
int packloss(M a){auto v=elts(a);int s=0;for(int i=0;i<(int)v.size();i++)for(int j=0;j<i;j++)s+=rt[v[i]^v[j]];return s;}
bool full(M m){return m[0]==~0ULL&&m[1]==~0ULL;}
vector<M>augment(M P){vector<M>R;int n=pc(P);if(n>9||n<8)return R;if(n==9){R.push_back(P);return R;}for(int x=0;x<128;x++)if(!get(P,x)){M Q=P;sb(Q,x);R.push_back(Q);}return R;}
int main(){ifstream f("a50-rank9-zero23-packing.log");string l;auto t=chrono::steady_clock::now();while(getline(f,l)){istringstream in(l);int id,z,res;long long prior;string s;in>>id>>s>>z>>s>>res>>s>>prior>>s;if(z!=2||(id!=32&&id!=959))continue;vector<int>T;int x;while(in>>x)T.push_back(x);assert(T.size()==14);
 fill(rt,rt+128,0);M TM{},TD{};for(int x:T){sb(TM,x);for(int y:T)sb(TD,x^y);}for(int i=0;i<14;i++)for(int j=0;j<i;j++)rt[T[i]^T[j]]++;
 for(int x=0;x<128;x++){adj[x]={};for(int y=0;y<128;y++)if(x!=y&&!rt[x^y])sb(adj[x],y);}
 E.clear();Q.clear();en=0;caphit=false;path={0};enum7(adj[0],6);assert(!caphit);
 vector<pair<M,M>>EX;for(M P:E)EX.push_back({P,neg(sum(P,TM))});
 long long compatible=0,first=0,second=0,crosspass=0;bool found=false;
 for(auto [P,C]:EX)for(auto [Q,F]:EX){if(Q<P)continue;
  M PQ=sum(P,Q);if(pc(PQ)<33)continue;
  int cnt[128]={},cnt2[128]={};for(int x:elts(C))for(int y:elts(Q))cnt[x^y]++;for(int x:elts(P))for(int y:elts(F))cnt2[x^y]++;
  for(int s=0;s<128;s++)if(cnt[s]>=7&&cnt2[s]>=7){
   compatible++;M Qs=sh(Q,s),Fs=sh(F,s),PG=sub(C,Qs),QG=sub(Fs,P);M PQs=sh(PQ,s);
   int af=9-pc(PG),bf=9-pc(QG);
   if(pc(un(un(sum(PG,QG),PQs),TM))+af*pc(QG)+bf*pc(PG)+af*bf<128)continue;
   if(pc(un(un(sum(PG,P),sum(QG,Qs)),TM))+8*(af+bf)<128)continue;
   if(pc(un(un(sum(PG,Qs),sum(QG,P)),M{1,0}))+8*(af+bf)<128)continue;
   M dd=un(un(TD,sum(P,P)),sum(Qs,Qs));dd=un(un(dd,sum(PG,PG)),sum(QG,QG));
   if(pc(dd)+af*pc(PG)+bf*pc(QG)<128)continue;
   for(M A:augment(PG)){
    first++;M H0=neg(un(sum(TM,A),P)),need=un(H0,QG);if(pc(need)>9)continue;
    M H1=neg(un(un(sum(TM,need),A),Qs));
    M g1=neg(un(un(sum(A,need),PQs),TM));
    M g2=neg(un(un(sum(A,P),sum(need,Qs)),TM));
    M g3=neg(un(un(sum(A,Qs),sum(need,P)),M{1,0}));
    M g0=neg(un(un(un(TD,sum(A,A)),sum(need,need)),un(sum(P,P),sum(Qs,Qs))));
    if(pc(need)==8){
      M allowed=neg(need);
      for(auto [H,K]:vector<pair<M,M>>{{H1,TM},{g1,A},{g2,Qs},{g3,P},{g0,need}}){
       if(pc(H)>pc(K)){allowed={};break;}
       for(int h:elts(H))allowed=inter(allowed,sh(K,h));
       if(!pc(allowed))break;
      }
      for(int b:elts(allowed)){M BB=need;sb(BB,b);second++;
       if(!full(un(un(sum(TM,BB),A),Qs)))continue;crosspass++;
       if(!full(un(un(sum(A,BB),PQs),TM)))continue;
       if(!full(un(un(sum(A,P),sum(BB,Qs)),TM)))continue;
       if(!full(un(un(sum(A,Qs),sum(BB,P)),M{1,0})))continue;
       M d0=TD;for(M X:{A,BB,P,Qs})d0=un(d0,sum(X,X));if(!full(d0))continue;
       found=true;cout<<"SOL "<<id<<endl;
      }continue;
    }
    for(M B:augment(need)){
     second++;if(!full(un(un(sum(TM,B),A),Qs)))continue;crosspass++;
     M d1=un(un(sum(A,B),PQs),TM);
     if(!full(d1))continue;
     M d2=un(un(sum(A,P),sum(B,Qs)),TM);
     if(!full(d2))continue;
     M d3=un(un(sum(A,Qs),sum(B,P)),M{1,0});
     if(!full(d3))continue;
     M d0=TD;for(M X:{A,B,P,Qs})d0=un(d0,sum(X,X));if(!full(d0))continue;
     found=true;cout<<"SOL "<<id<<endl;
    }
   }
  }
 }
 cout<<"id "<<id<<" compatible "<<compatible<<" first "<<first<<" second "<<second<<" crosspass "<<crosspass<<" full "<<found<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
 }}
