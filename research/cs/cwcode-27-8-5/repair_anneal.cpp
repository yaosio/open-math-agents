#include <bits/stdc++.h>
using namespace std; using ull=unsigned long long;
struct B{int p[5],e[10];ull m[4]={};};
int main(int argc,char**argv){if(argc<4)return 1;ifstream f(argv[1]);int M;f>>M;vector<B>a(M);int cap[25],degree[25]={};for(int &x:cap)f>>x;bool sp[25]={};int nsp;f>>nsp;while(nsp--){int x;f>>x;sp[x]=1;}for(B&b:a){for(int&x:b.p)f>>x;for(int&x:b.e){f>>x;b.m[x/64]|=1ull<<(x%64);}}
 long long limit=atoll(argv[2]);mt19937_64 rng(atoll(argv[3]));int cnt[228]={};ull occupied[4]={};int cur[20]={};int best=INT_MAX;int prev=0;int E=0,P=0;
 auto penalty=[&](int i,int x){return sp[i]?abs(x-cap[i]):max(0,x-cap[i]);};
 auto add=[&](int j){for(int e:a[j].e){if(cnt[e]++)E++;else occupied[e/64]|=1ull<<(e%64);}for(int p:a[j].p){P+=penalty(p,degree[p]+1)-penalty(p,degree[p]);degree[p]++;}};
 auto rem=[&](int j){for(int e:a[j].e){if(--cnt[e])E--;else occupied[e/64]&=~(1ull<<(e%64));}for(int p:a[j].p){P+=penalty(p,degree[p]-1)-penalty(p,degree[p]);degree[p]--;}};
 auto energy=[&](){return E+P;};
 for(int p=0;p<25;p++)P+=penalty(p,0);
 for(int i=0;i<20;i++){cur[i]=rng()%M;add(cur[i]);}
 auto start=chrono::steady_clock::now();long long last=0;
 for(long long it=0;it<limit;it++){
  if(energy()<best){best=energy();last=it;cerr<<argv[1]<<" "<<it<<" best "<<best<<" pair "<<E<<" degree "<<P<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";ofstream out(string(argv[1])+".best");for(int i:cur){out<<i<<"\n";}if(!best)return 0;}
  int j=rng()%20;
  if(rng()%10<8){int bscore=-1;for(int r=0;r<5;r++){int k=rng()%20,s=0;for(int e:a[cur[k]].e)s+=cnt[e]>1;for(int p:a[cur[k]].p)s+=degree[p]>cap[p];if(s>bscore)bscore=s,j=k;}}
  int old=cur[j],before=energy();rem(old);int dp[25];for(int i=0;i<25;i++)dp[i]=penalty(i,degree[i]+1)-penalty(i,degree[i]);
  // Score all candidates, with random tie-breaking. Occasional noise/restarts.
  int chosen=-1,score=INT_MAX,ties=0;int oldscore=0;double heat=0.1+0.8*min(1.0,double(it-last)/50000.0);
  for(int k=0;k<M;k++){const B&b=a[k];int s=__builtin_popcountll(b.m[0]&occupied[0])+__builtin_popcountll(b.m[1]&occupied[1])+__builtin_popcountll(b.m[2]&occupied[2])+__builtin_popcountll(b.m[3]&occupied[3]);s+=dp[b.p[0]]+dp[b.p[1]]+dp[b.p[2]]+dp[b.p[3]]+dp[b.p[4]];if(k==old){oldscore=s;continue;}if(s<score)score=s,chosen=k,ties=1;else if(s==score&&rng()%++ties==0)chosen=k;}
  if(score>oldscore && generate_canonical<double,53>(rng)>exp(double(oldscore-score)/heat))chosen=old;
  cur[j]=chosen;add(chosen);
  if(it-last>120000){last=it;for(int r=0;r<3;r++){int k=rng()%20;rem(cur[k]);cur[k]=rng()%M;add(cur[k]);}}
 }
 cerr<<"DONE best="<<best<<" sec="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}
