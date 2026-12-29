// Direct full 2187-word, fixed-cardinality100 weighted conflict descent from near-witnesses.
#include <bits/stdc++.h>
using namespace std;constexpr int N=2187,K=7;
unsigned packed[N];vector<int>nb[N];static unsigned short W[N][N];
vector<int>allowed;bool permitWord[N];int hd(int a,int b){unsigned z=packed[a]^packed[b];return __builtin_popcount((z|(z>>1))&0x5555);}
struct State{
 vector<int>A;array<bool,N>in{};array<int,N>cnt{},score{},tabu{};int E=0,iter=0;mt19937 rng;
 State(int seed):rng(seed){}
 void put(int x){in[x]=true;A.push_back(x);E+=cnt[x];for(int y:nb[x]){cnt[y]++;score[y]+=W[x][y];}}
 void del(int x){in[x]=false;E-=cnt[x];for(int y:nb[x]){cnt[y]--;score[y]-=W[x][y];}auto i=find(A.begin(),A.end(),x);*i=A.back();A.pop_back();}
 void penalty(){for(int x:A)for(int y:nb[x])if(in[y]&&x<y){if(W[x][y]<1000){W[x][y]++;W[y][x]++;score[x]++;score[y]++;}}}
 void save(string path){ofstream f(path);for(int x:A)f<<x<<" ";f<<"\n";}
};
int main(int ac,char**av){
 ifstream uf(av[5]);int n;uf>>n;for(int i=0;i<n;i++){int w;uf>>w;assert(w>=0&&w<N&&!permitWord[w]);allowed.push_back(w);permitWord[w]=true;}
 for(int i=0;i<N;i++){int x=i;for(int j=0;j<K;j++){packed[i]|=(x%3)<<(2*j);x/=3;}}
 for(int i:allowed)for(int j:allowed)if(i<j&&hd(i,j)<3){nb[i].push_back(j);nb[j].push_back(i);W[i][j]=W[j][i]=1;}
 int seed=atoi(av[1]),seconds=atoi(av[2]),pairrate=atoi(av[3]);long long maxsteps=ac>4?atoll(av[4]):LLONG_MAX;State s(seed);vector<int>base(100);for(int&x:base){cin>>x;assert(x>=0&&x<N&&permitWord[x]&&!s.in[x]);s.put(x);}int best=s.E;auto t=chrono::steady_clock::now();vector<vector<int>>saved;long long one=0,steps=0;int since=0;unordered_set<string> exactNear;uint64_t pairsTested=0,pairMoves=0,totalPool=0;
 while(steps<maxsteps&&chrono::duration<double>(chrono::steady_clock::now()-t).count()<seconds){
  ++steps;++s.iter;
  if(s.E==0){s.save("/tmp/a373-union-heuristic-answer.txt");cout<<"ANSWER steps "<<steps<<endl;return 0;}
  if(s.E==1){one++;
   vector<int>sorted=s.A;sort(sorted.begin(),sorted.end());
   string key;key.resize(2*sorted.size());
   for(size_t j=0;j<sorted.size();j++){key[2*j]=char(sorted[j]&255);key[2*j+1]=char(sorted[j]>>8);}
   if(exactNear.size()<1000000)exactNear.insert(move(key));
if(saved.size()<2){bool far=true;for(auto&q:saved){int n=0;for(int x:q)n+=s.in[x];if(n>89){far=false;break;}}if(far){saved.push_back(s.A);s.save("/tmp/a373-union-heuristic-"+to_string(pairrate)+"-"+to_string(seed)+"-near-"+to_string(saved.size())+".txt");cout<<"one conflict distinct "<<saved.size()<<" step "<<steps<<endl;}}}
  int x=-1;
  bool randomMove=s.rng()%100<12;
  if(!randomMove){int bm=-1,n=0;for(int v:s.A)if(s.cnt[v]){int z=s.score[v]+4*s.cnt[v];if(z>bm){bm=z;x=v;n=1;}else if(z==bm&&s.rng()%++n==0)x=v;}}
  if(x<0)x=s.A[s.rng()%s.A.size()];
  // Increase current conflict penalties periodically, while retaining original
  // conflict count as the ultimate objective. This pushes across near-code traps.
  if(since%20==19)s.penalty();
  int old=s.E;s.del(x);
  if(int(s.rng()%100)<pairrate){
   int y=s.A[s.rng()%s.A.size()];
   // Prefer a removal that unlocks a nearly available word. This is
   // the same blocker idea as the exact minimal-deletion repair.
   vector<int>eligible;
   for(int j:allowed)if(!s.in[j]&&j!=x&&s.cnt[j]==1)eligible.push_back(j);
   if(!eligible.empty()&&s.rng()%100<75){
    int v=eligible[s.rng()%eligible.size()];
    for(int w:nb[v])if(s.in[w]){y=w;break;}
   }
   s.del(y);
   // Exact best two-word insertion in the FULL residual alphabet.
   // The pair penalty is nonnegative, so the sum of individual costs
   // lower-bounds the pair. An incumbent bounds every candidate.
   vector<pair<int,int>> pool;pool.reserve(N);
   auto score=[&](int j){return s.score[j]+4*s.cnt[j]+(s.tabu[j]>s.iter?12:0);};
   auto cost=[&](int a,int b){return score(a)+score(b)+(W[a][b]?W[a][b]+4:0);};
   int u=x,v=y,zmin=cost(x,y),mn=INT_MAX,n=0;
   int f=-1,g=-1;
   for(int j:allowed)if(!s.in[j]){
    int z=score(j);mn=min(mn,z);pool.emplace_back(z,j);
    if(f<0||z<score(f)){g=f;f=j;}else if(g<0||z<score(g))g=j;
   }
   if(g>=0&&cost(f,g)<zmin){u=f;v=g;zmin=cost(f,g);}
   // At least one selected pair has cost zmin, and every pair containing
   // an individual cost > zmin-mn is strictly worse than this incumbent.
   pool.erase(remove_if(pool.begin(),pool.end(),[&](auto q){return q.first>zmin-mn;}),pool.end());
   sort(pool.begin(),pool.end());
   ++pairMoves;totalPool+=pool.size();
   for(int i=0;i<int(pool.size());i++){
    if(i+1==int(pool.size())||pool[i].first+pool[i+1].first>zmin)break;
    for(int j=i+1;j<int(pool.size());j++){
     int lo=pool[i].first+pool[j].first;if(lo>zmin)break;
     int a=pool[i].second,b=pool[j].second;++pairsTested;
     int z=lo+(W[a][b]?W[a][b]+4:0);
     if(z<zmin|| (z==zmin&&s.rng()%++n==0)){if(z<zmin)n=1;zmin=z;u=a;v=b;}
    }
   }
   if(ac>6&&pairMoves<=100){
    int brute=INT_MAX;for(int a:allowed)if(!s.in[a])for(int b:allowed)if(b>a&&!s.in[b])brute=min(brute,cost(a,b));
    assert(brute==zmin&&cost(u,v)==brute);
   }
   s.put(u);s.put(v);
   if(!s.in[x])s.tabu[x]=s.iter+7+s.rng()%31;
   if(!s.in[y])s.tabu[y]=s.iter+7+s.rng()%31;
   if(s.E<best){best=s.E;since=0;cout<<"best "<<best<<" step "<<steps<<endl;}else since++;
   continue;
  }
  int y=-1,bm=INT_MAX,n=0;for(int j:allowed){if(s.in[j]||j==x)continue;int newE=s.E+s.cnt[j];if(s.tabu[j]>s.iter&&newE>=best)continue;
   int z=s.score[j]+4*s.cnt[j];if(z<bm){bm=z;y=j;n=1;}else if(z==bm&&s.rng()%++n==0)y=j;}
  if(y<0)y=x;s.put(y);s.tabu[x]=s.iter+7+s.rng()%31;
  if(s.E<best){best=s.E;since=0;cout<<"best "<<best<<" step "<<steps<<endl;}else since++;
  if(steps%200000==0&&s.E>5){while(!s.A.empty())s.del(s.A.back());auto q=saved.empty()?base:saved[s.rng()%saved.size()];for(int v:q)s.put(v);
    for(int i=0;i<N;i++){s.tabu[i]=0;for(int j:nb[i])if(i<j){int d=(W[i][j]-1)/2;W[i][j]-=d;W[j][i]-=d;if(s.in[i])s.score[j]-=d;if(s.in[j])s.score[i]-=d;}}}
  if(steps%100000==0)cout<<"steps "<<steps<<" current "<<s.E<<" best "<<best<<" one "<<one<<" saved "<<saved.size()<<endl;
 }
 cout<<"END steps "<<steps<<" best "<<best<<" one "<<one<<" distinct "<<saved.size()<<" exact-near "<<exactNear.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" pairMoves "<<pairMoves<<" pairTests "<<pairsTested<<" poolTotal "<<totalPool<<endl;
}
