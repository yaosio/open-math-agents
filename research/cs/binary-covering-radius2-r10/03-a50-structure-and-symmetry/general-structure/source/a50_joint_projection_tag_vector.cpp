#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int P[50],C[512],W[512],pop[512];mt19937_64 rng(20261227);
vector<U>edge[512];U rows[50],charneg[512],basis[50];int freev[50],nf;
int pc(U x){return __builtin_popcountll(x);}
bool insertrow(U r){U z=r&((1ULL<<50)-1);while(z){int k=63-__builtin_clzll(z);if(rows[k])r^=rows[k],z=r&((1ULL<<50)-1);else{rows[k]=r;return true;}}return !(r>>50);}
U complete(U b){for(int i=0;i<50;i++)if(rows[i]&&((pc(rows[i]&b)&1)!=int(rows[i]>>50&1)))b^=1ULL<<i;return b;}

// 64 simultaneous candidate tag vectors. Each column bitmask says
// which candidates set the tag of that vertex; pair XOR gives 64 answers.
pair<int,U> batch(const vector<U>&L){
 int best=9999;U bb=0;
 for(int start=0;start<(int)L.size();start+=64){
  int n=min(64,(int)L.size()-start);U v[50]={},count[11]={},active=n==64?~0ULL:((1ULL<<n)-1);
  for(int j=0;j<n;j++)for(U x=L[start+j];x;x&=x-1)v[__builtin_ctzll(x)]|=1ULL<<j;
  auto bump=[&](U m){m&=active;for(int k=0;m;k++){U next=count[k]&m;count[k]^=m;m=next;}};
  for(int d=0;d<512;d++){U one=0,zero=0;for(U e:edge[d]){int i=__builtin_ctzll(e);int j=63-__builtin_clzll(e);U a=v[i]^v[j];one|=a;zero|=~a;if(!d)bump(~a);}
   bump(~one);if(d)bump(~zero);
  }
  for(int j=0;j<n;j++){int c=0;for(int k=0;k<11;k++)c|=int(count[k]>>j&1)<<k;if(c<best){best=c;bb=L[start+j];}}
 }
 return {best,bb};
}
struct Eval{int obj,def,bad;U bits;};
Eval eval(){
 for(int d=0;d<512;d++)edge[d].clear();fill(rows,rows+50,0);int bad=0;
 for(int i=0;i<50;i++)for(int j=0;j<i;j++)edge[P[i]^P[j]].push_back((1ULL<<i)|(1ULL<<j));
 for(int d=0;d<512;d++)if(edge[d].size()==2-(d==0)){U r=1ULL<<50;for(U e:edge[d])r^=e;if(!insertrow(r))bad++;}
 // Global affine shear of tag bits. Every tight bucket equation invariant.
 insertrow(1);bool span[512]={};span[0]=true;for(int i=1;i<50;i++){int p=P[i]^P[0];if(!span[p]){bool T[512];copy(span,span+512,T);for(int x=0;x<512;x++)if(T[x])span[x^p]=true;assert(insertrow(1ULL<<i));}}
 nf=0;for(int i=0;i<50;i++)if(!rows[i])freev[nf++]=i;U b=complete(0);
 for(int i=0;i<nf;i++)basis[i]=b^complete(1ULL<<freev[i]);
 vector<U>L;int lim=1<<min(7,nf);
 for(int k=0;k<lim;k++){U x=b;if(nf<=7){for(int j=0;j<nf;j++)if(k>>j&1)x^=basis[j];}else{if(k)for(int j=0;j<nf;j++)if(rng()&1)x^=basis[j];}L.push_back(x);}
 auto [best,bb]=batch(L);
 vector<U>delta;
 for(int i=0;i<50;i++)if(rows[i]){U x=0;for(int j=0;j<50;j++)if(rows[j]&&((pc(rows[j]&x)&1)!=(i==j)))x^=1ULL<<j;delta.push_back(x);}
 for(int i=0;i<nf;i++)delta.push_back(basis[i]);
 for(int i=0;i<50;i++)delta.push_back(1ULL<<i);
 for(int iter=0;iter<2;iter++){
  L.clear();L.push_back(bb);for(U v:delta)L.push_back(bb^v);auto [s,x]=batch(L);if(s>=best)break;best=s;bb=x;
 }
 // Score exact missing/duplicate plus a mild preference for fewer contradicting equations.
 return {best+bad/3,best,bad,bb};
}
void setup(){fill(C,C+512,0);fill(pop,pop+512,0);fill(W,W+512,0);for(int p:P){pop[p]++;for(int u=1;u<512;u++)W[u]+=__builtin_parity(u&p)?-1:1;}for(int i=0;i<50;i++)for(int j=0;j<i;j++)C[P[i]^P[j]]++;}
vector<pair<int,int>>neighbors(){
 vector<pair<int,int>>L;int cnt[512];for(int i=0;i<50;i++){
 int a=P[i];if(i&&a==P[i-1])continue;
 copy(C,C+512,cnt);pop[a]--;vector<pair<int,int>>D;
 for(int j=0;j<50;j++)if(j!=i)cnt[a^P[j]]--;
 for(int d=0;d<512;d++)if(cnt[d]<2-(d==0))D.push_back({d,2-(d==0)-cnt[d]});
 vector<int>cand;
 if(D.empty()){for(int p=0;p<512;p++)cand.push_back(p);}else{
  auto [d,k]=D[0];for(int y=0;y<512;y++)if(pop[y]>=k)cand.push_back(y^d);
 }
 for(int p:cand)if(p!=a){bool ok=true;for(auto [d,k]:D)if(pop[p^d]<k){ok=false;break;}if(!ok)continue;int del=a^p;
  for(int u=1;u<512;u++){int w=W[u];if(__builtin_parity(u&del))w+=__builtin_parity(u&a)?2:-2;if(abs(w)>18){ok=false;break;}}
  if(ok)L.push_back({i,p});
 }
 pop[a]++;
 }
 return L;
}
void report(const char*tag,int best,int id,Eval e){cout<<tag<<" "<<best<<" seed "<<id<<" bad "<<e.bad<<" ";for(int i=0;i<50;i++)cout<<(P[i]|(int(e.bits>>i&1)<<9))<<",";cout<<endl;}
int main(int argc,char**argv){int steps=atoi(argv[1]),samples=atoi(argv[2]),limit=atoi(argv[3]),id=0,global=999;
 while(id<limit&&cin>>P[0]){for(int i=1;i<50;i++)cin>>P[i];setup();Eval e=eval();int best=e.def,prev=e.obj,last=0;int bestP[50];copy(P,P+50,bestP);int tabu[50][512]={};
 for(int t=1;t<=steps;t++){
  if(e.def<global){global=e.def;report("BEST",global,id,e);}if(!e.def){report("WITNESS",0,id,e);return 0;}
  if(e.def<best){best=e.def;copy(P,P+50,bestP);last=t;}
  auto L=neighbors();if(L.empty())break;shuffle(L.begin(),L.end(),rng);int bi=-1,bp=-1,bestobj=9999;Eval be{};
  for(int j=0;j<min(samples,(int)L.size());j++){auto [i,p]=L[j];int a=P[i];P[i]=p;Eval q=eval();P[i]=a;
   if(tabu[i][p]>t&&q.def>=best)continue;
   if(q.obj<bestobj){bi=i;bp=p;be=q;bestobj=q.obj;}
  }
  if(bi<0){auto [i,p]=L[0];bi=i;bp=p;int a=P[i];P[i]=p;be=eval();P[i]=a;}
  int a=P[bi];P[bi]=bp;tabu[bi][a]=t+3+rng()%8;e=be;setup();
  if(t-last>100){copy(bestP,bestP+50,P);setup();for(int j=0;j<3;j++){auto L2=neighbors();if(L2.empty())break;auto [i,p]=L2[rng()%L2.size()];P[i]=p;setup();}e=eval();last=t;memset(tabu,0,sizeof(tabu));}
 }
 cerr<<"seed "<<id++<<" best "<<best<<" global "<<global<<endl;
 }
}
