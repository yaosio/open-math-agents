// Direct full 2187-word, fixed-cardinality100 weighted conflict descent from near-witnesses.
#include <bits/stdc++.h>
using namespace std;constexpr int N=2187,K=7;
unsigned packed[N];vector<int>nb[N];static unsigned short W[N][N];
int hd(int a,int b){unsigned z=packed[a]^packed[b];return __builtin_popcount((z|(z>>1))&0x5555);}
struct State{
 vector<int>A;array<bool,N>in{};array<int,N>cnt{},score{},tabu{};int E=0,iter=0;mt19937 rng;
 State(int seed):rng(seed){}
 void put(int x){in[x]=true;A.push_back(x);E+=cnt[x];for(int y:nb[x]){cnt[y]++;score[y]+=W[x][y];}}
 void del(int x){in[x]=false;E-=cnt[x];for(int y:nb[x]){cnt[y]--;score[y]-=W[x][y];}auto i=find(A.begin(),A.end(),x);*i=A.back();A.pop_back();}
 void penalty(){for(int x:A)for(int y:nb[x])if(in[y]&&x<y){if(W[x][y]<1000){W[x][y]++;W[y][x]++;score[x]++;score[y]++;}}}
 void save(string path){ofstream f(path);for(int x:A)f<<x<<" ";f<<"\n";}
};
int main(int ac,char**av){
 for(int i=0;i<N;i++){int x=i;for(int j=0;j<K;j++){packed[i]|=(x%3)<<(2*j);x/=3;}}
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(hd(i,j)<3){nb[i].push_back(j);nb[j].push_back(i);W[i][j]=W[j][i]=1;}
 int seed=atoi(av[1]),seconds=atoi(av[2]);State s(seed);vector<int>base(100);for(int&x:base){cin>>x;s.put(x);}int best=s.E;auto t=chrono::steady_clock::now();vector<vector<int>>saved;long long one=0,steps=0;int since=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t).count()<seconds){
  ++steps;++s.iter;
  if(s.E==0){s.save("/tmp/a373-direct-near-answer.txt");cout<<"ANSWER steps "<<steps<<endl;return 0;}
  if(s.E==1){one++;if(saved.size()<24){bool far=true;for(auto&q:saved){int n=0;for(int x:q)n+=s.in[x];if(n>89){far=false;break;}}if(far){saved.push_back(s.A);s.save("/tmp/a373-tabu-"+to_string(seed)+"-near-"+to_string(saved.size())+".txt");cout<<"one conflict distinct "<<saved.size()<<" step "<<steps<<endl;}}}
  int x=-1;
  bool randomMove=s.rng()%100<12;
  if(!randomMove){int bm=-1,n=0;for(int v:s.A)if(s.cnt[v]){int z=s.score[v]+4*s.cnt[v];if(z>bm){bm=z;x=v;n=1;}else if(z==bm&&s.rng()%++n==0)x=v;}}
  if(x<0)x=s.A[s.rng()%s.A.size()];
  // Increase current conflict penalties periodically, while retaining original
  // conflict count as the ultimate objective. This pushes across near-code traps.
  if(since%20==19)s.penalty();
  int old=s.E;s.del(x);
  int y=-1,bm=INT_MAX,n=0;for(int j=0;j<N;j++){if(s.in[j]||j==x)continue;int newE=s.E+s.cnt[j];if(s.tabu[j]>s.iter&&newE>=best)continue;
   int z=s.score[j]+4*s.cnt[j];if(z<bm){bm=z;y=j;n=1;}else if(z==bm&&s.rng()%++n==0)y=j;}
  if(y<0)y=x;s.put(y);s.tabu[x]=s.iter+7+s.rng()%31;
  if(s.E<best){best=s.E;since=0;cout<<"best "<<best<<" step "<<steps<<endl;}else since++;
  if(steps%200000==0&&s.E>5){while(!s.A.empty())s.del(s.A.back());auto q=saved.empty()?base:saved[s.rng()%saved.size()];for(int v:q)s.put(v);
    for(int i=0;i<N;i++){s.tabu[i]=0;for(int j:nb[i])if(i<j){int d=(W[i][j]-1)/2;W[i][j]-=d;W[j][i]-=d;if(s.in[i])s.score[j]-=d;if(s.in[j])s.score[i]-=d;}}}
  if(steps%100000==0)cout<<"steps "<<steps<<" current "<<s.E<<" best "<<best<<" one "<<one<<" saved "<<saved.size()<<endl;
 }
 cout<<"END steps "<<steps<<" best "<<best<<" one "<<one<<" distinct "<<saved.size()<<endl;
}
