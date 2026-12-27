#include<bits/stdc++.h>
using namespace std;using U=uint64_t;using M=array<U,2>;
void sb(M&m,int x){m[x>>6]|=1ULL<<(x&63);}int pc(M m){return __builtin_popcountll(m[0])+__builtin_popcountll(m[1]);}M inter(M a,M b){return {a[0]&b[0],a[1]&b[1]};}M un(M a,M b){return {a[0]|b[0],a[1]|b[1]};}int first(M m){return m[0]?__builtin_ctzll(m[0]):m[1]?64+__builtin_ctzll(m[1]):-1;}void rm(M&m,int x){m[x>>6]&=~(1ULL<<(x&63));}
M adj[128],TM[128];U parity[128];bool used[128];long long nodes;bool caphit;const long long CAP=200000;
bool append(M cov,U par,int n,int slack,int weight,int lo){
 if(++nodes>CAP){caphit=true;return false;}
 if(!n)return __builtin_popcountll(par)<=weight;
 for(int x=lo;x<128;x++)if(!used[x]){
  U p=par^parity[x];if(n==1&&__builtin_popcountll(p)>weight)continue;
  int k=pc(inter(cov,TM[x]));if(k>slack)continue;
  if(append(un(cov,TM[x]),p,n-1,slack-k,weight,x+1))return true;if(caphit)return false;
 }return false;
}
bool base(M C,M cov,U par,int n,int ext,int slack,int weight){
 if(++nodes>CAP){caphit=true;return false;}
 if(!n)return append(cov,par,ext,slack,weight,1);
 if(pc(C)<n)return false;
 while(pc(C)>=n){int x=first(C);rm(C,x);used[x]=true;if(base(inter(C,adj[x]),un(cov,TM[x]),par^parity[x],n-1,ext,slack,weight))return true;used[x]=false;if(caphit)return false;}
 return false;
}
int solve(int s,int wt){nodes=0;caphit=false;fill(used,used+128,false);used[0]=true;int ext=s/2;
 bool a=base(adj[0],TM[0],parity[0],7-ext,ext,s,wt);return a?1:caphit?2:0;}
int main(){ifstream in("a50-rank9-pairblock-shapes.in");int id,n1,d1,d2,total=0;long long work=0;int closed[3]={},num[3]={},cap=0;auto now=chrono::steady_clock::now();while(in>>id>>n1>>d1>>d2){vector<int>T(14-n1);for(int&x:T)in>>x;bool D[128]={};for(int x:T)for(int y:T)D[x^y]=true;
 set<int> H{0,d2};if(n1==2){H.insert(d1);H.insert(d1^d2);}int F[128],N=0;map<int,int>ix;
 for(int x=0;x<128;x++){int a=127;for(int y:H)a=min(a,x^y);if(!ix.count(a))ix[a]=N++;F[x]=ix[a];}assert(N==32||N==64);
 // labels assigned by first occurrence of cosets = linear basis for this XOR quotient.
 assert(F[0]==0);for(int x=0;x<128;x++)for(int y:T)assert(F[x^y]==(F[x]^F[y]));
 U tau=0;for(int y:T)tau^=1ULL<<F[y];bool aper=true;
 for(int v=1;v<N;v++){U p=0;for(U z=tau;z;z&=z-1)p|=1ULL<<(__builtin_ctzll(z)^v);if(p==tau)aper=false;}
 for(int x=0;x<128;x++){TM[x]={};adj[x]={};parity[x]=0;for(int y:T){sb(TM[x],x^y);parity[x]^=1ULL<<F[x^y];}for(int y=0;y<128;y++)if(!D[x^y])sb(adj[x],y);}
 int r[4],ss[4],ww[4],k=n1==2?3:4;if(n1==2){ss[0]=0;ww[0]=0;ss[1]=2;ww[1]=aper?0:2;ss[2]=4;ww[2]=4;}
 else{ss[0]=0;ww[0]=8;ss[1]=2;ww[1]=10;ss[2]=1;ww[2]=10;ss[3]=3;ww[3]=12;}
 for(int i=0;i<k;i++){if(i&&r[i-1]==1&&ss[i]>=ss[i-1]&&ww[i]>=ww[i-1]){r[i]=1;continue;}
  r[i]=solve(ss[i],ww[i]);work+=nodes;cap+=r[i]==2;}
 bool no=true;for(int i=0;i<k;i++)no&=r[i]==0;
 total++;num[n1]++;closed[n1]+=no;
 cout<<id<<" n1 "<<n1<<" aper "<<aper<<" res";for(int i=0;i<k;i++)cout<<" "<<r[i];cout<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 if(total%1000==0)cerr<<"total "<<total<<" closed "<<closed[1]<<" "<<closed[2]<<" work "<<work<<" cap "<<cap<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-now).count()<<endl;
 }cerr<<"FINAL "<<total<<" closed "<<closed[1]<<" "<<closed[2]<<" cap "<<cap<<" work "<<work<<endl;}
