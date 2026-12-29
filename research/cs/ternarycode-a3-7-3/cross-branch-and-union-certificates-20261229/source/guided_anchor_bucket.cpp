// Direct full 2187-word, fixed-cardinality100 weighted conflict descent from near-witnesses.
#include <bits/stdc++.h>
using namespace std;constexpr int N=2187,K=7;
unsigned packed[N];vector<int>nb[N];static unsigned short W[N][N];
vector<pair<vector<int>,vector<int>>> rules;bool ruleMode=false;int hd(int a,int b){unsigned z=packed[a]^packed[b];return __builtin_popcount((z|(z>>1))&0x5555);}
// Intrusive constant-time buckets for all currently unselected words.
struct State{
 static constexpr int M=100000, B=(M+63)/64, BB=(B+63)/64;
 vector<int>A;array<bool,N>in{},fixed{};array<int,N>cnt{},score{},tabu{},pr{},nx{},bk{},cp{};
 vector<int>head,ones;array<uint64_t,B>bit{};array<uint64_t,BB>top{};
 int E=0,iter=0;mt19937 rng;
 State(int seed):head(M,-1),rng(seed){bk.fill(-1);cp.fill(-1);for(int i=0;i<N;i++)ins(i);}
 int val(int x){return score[x]+4*cnt[x];}
 void mark(int k){bit[k/64]|=1ull<<(k%64);top[k/4096]|=1ull<<((k/64)%64);}
 void unmark(int k){auto &z=bit[k/64];z&=~(1ull<<(k%64));if(!z)top[k/4096]&=~(1ull<<((k/64)%64));}
 void ins(int x){assert(!in[x]&&bk[x]<0);int k=val(x);assert(k>=0&&k<M);bk[x]=k;pr[x]=-1;nx[x]=head[k];if(nx[x]>=0)pr[nx[x]]=x;else mark(k);head[k]=x;if(cnt[x]==1){cp[x]=ones.size();ones.push_back(x);}}
 void rem(int x){int k=bk[x];assert(k>=0);int p=pr[x],q=nx[x];if(p>=0)nx[p]=q;else head[k]=q;if(q>=0)pr[q]=p;if(head[k]<0)unmark(k);bk[x]=-1;if(cp[x]>=0){int j=cp[x],w=ones.back();ones[j]=w;cp[w]=j;ones.pop_back();cp[x]=-1;}}
 void change(int y,int dc,int ds){if(!in[y])rem(y);cnt[y]+=dc;score[y]+=ds;if(!in[y])ins(y);}
 void put(int x){rem(x);in[x]=true;A.push_back(x);E+=cnt[x];for(int y:nb[x])change(y,1,W[x][y]);}
 void del(int x){assert(in[x]&&!fixed[x]);E-=cnt[x];for(int y:nb[x])change(y,-1,-W[x][y]);in[x]=false;ins(x);auto i=find(A.begin(),A.end(),x);*i=A.back();A.pop_back();}
 void penalty(){for(int x:A)for(int y:nb[x])if(in[y]&&x<y){if(W[x][y]<1000){W[x][y]++;W[y][x]++;score[x]++;score[y]++;}}}
 template<class F> void upto(int limit,F f){for(int q=0;q<BB;q++){uint64_t t=top[q];while(t){int j=64*q+__builtin_ctzll(t);t&=t-1;if(j*64>limit)return;uint64_t b=bit[j];while(b){int k=64*j+__builtin_ctzll(b);b&=b-1;if(k>limit)return;for(int x=head[k];x>=0;x=nx[x])f(k,x);}}}}
 int ruleviol(int a=-1,int b=-1)const{int count=0;auto present=[&](int w){return in[w]||w==a||w==b;};for(const auto&[p,q]:rules){bool trigger=true;for(int w:p)if(!present(w)){trigger=false;break;}if(trigger){for(int w:q)if(present(w)){trigger=false;break;}count+=trigger;}}return count;}
 int minimum(){for(int q=0;q<BB;q++)if(top[q]){int j=q*64+__builtin_ctzll(top[q]);return j*64+__builtin_ctzll(bit[j]);}return M;}
 void rebuild(){fill(head.begin(),head.end(),-1);bit.fill(0);top.fill(0);bk.fill(-1);cp.fill(-1);ones.clear();for(int i=0;i<N;i++)if(!in[i])ins(i);}
 void audit(){int z=0;for(int i=0;i<N;i++){int c=0,w=0;for(int y:nb[i])if(in[y])c++,w+=W[i][y];assert(c==cnt[i]&&w==score[i]);if(in[i]){z+=c;assert(bk[i]<0&&cp[i]<0);}else{assert(bk[i]==val(i));assert((cp[i]>=0)==(cnt[i]==1));}}assert(z==2*E);}
 void save(string path){ofstream f(path);for(int x:A)f<<x<<" ";f<<"\n";}
};
int main(int ac,char**av){
 for(int i=0;i<N;i++){int x=i;for(int j=0;j<K;j++){packed[i]|=(x%3)<<(2*j);x/=3;}}
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(hd(i,j)<3){nb[i].push_back(j);nb[j].push_back(i);W[i][j]=W[j][i]=1;}
 int seed=atoi(av[1]),seconds=atoi(av[2]),pairrate=atoi(av[3]);ruleMode=atoi(av[6]);ifstream rf("/tmp/a373-guided-rules.txt");int nr;rf>>nr;for(int i=0;i<nr;i++){int p,q;rf>>p;vector<int>a(p);for(int&w:a)rf>>w;rf>>q;vector<int>b(q);for(int&w:b)rf>>w;rules.emplace_back(a,b);}long long maxsteps=ac>4?atoll(av[4]):LLONG_MAX;State s(seed);vector<int>base(100);for(int&x:base){cin>>x;assert(x>=0&&x<N&&!s.in[x]);s.put(x);}for(int x:{0,973,812}){assert(s.in[x]);s.fixed[x]=true;}int best=s.E;auto t=chrono::steady_clock::now();vector<vector<int>>saved;long long one=0,steps=0,ruleClean=0;int since=0;unordered_set<string> exactNear;uint64_t pairsTested=0,pairMoves=0,totalPool=0;
 while(steps<maxsteps&&chrono::duration<double>(chrono::steady_clock::now()-t).count()<seconds){
  ++steps;++s.iter;if(ac>7&&steps%25==0)s.audit();
  if(s.E==0){s.save("/tmp/a373-guided-anchor-answer.txt");cout<<"ANSWER steps "<<steps<<endl;return 0;}
  if(s.E==1){one++;ruleClean+=s.ruleviol()==0;
   vector<int>sorted=s.A;sort(sorted.begin(),sorted.end());
   string key;key.resize(2*sorted.size());
   for(size_t j=0;j<sorted.size();j++){key[2*j]=char(sorted[j]&255);key[2*j+1]=char(sorted[j]>>8);}
   exactNear.insert(move(key));
if(saved.size()<24){bool far=true;for(auto&q:saved){int n=0;for(int x:q)n+=s.in[x];if(n>89){far=false;break;}}if(far){saved.push_back(s.A);s.save("/tmp/a373-guided-anchor-"+to_string(ruleMode)+"-"+to_string(seed)+"-near-"+to_string(saved.size())+".txt");cout<<"one conflict distinct "<<saved.size()<<" step "<<steps<<endl;}}}
  int x=-1;
  bool randomMove=s.rng()%100<12;
  if(!randomMove){int bm=-1,n=0;for(int v:s.A)if(!s.fixed[v]&&s.cnt[v]){int z=s.score[v]+4*s.cnt[v];if(z>bm){bm=z;x=v;n=1;}else if(z==bm&&s.rng()%++n==0)x=v;}}
  if(x<0){do{x=s.A[s.rng()%s.A.size()];}while(s.fixed[x]);}
  // Increase current conflict penalties periodically, while retaining original
  // conflict count as the ultimate objective. This pushes across near-code traps.
  if(since%20==19)s.penalty();
  int old=s.E;s.del(x);
  if(int(s.rng()%100)<pairrate){
   int y;do{y=s.A[s.rng()%s.A.size()];}while(s.fixed[y]);
   // Prefer a removal that unlocks a nearly available word. This is
   // the same blocker idea as the exact minimal-deletion repair.
   if(!s.ones.empty()&&s.rng()%100<75){
    int v=s.ones[s.rng()%s.ones.size()];
    if(v!=x)for(int w:nb[v])if(s.in[w]&&!s.fixed[w]){y=w;break;}
   }
   s.del(y);
   // Exact best two-word insertion in the FULL residual alphabet.
   // The pair penalty is nonnegative, so the sum of individual costs
   // lower-bounds the pair. An incumbent bounds every candidate.
   vector<pair<int,int>> pool;pool.reserve(128);
   auto score=[&](int j){return s.val(j)+(s.tabu[j]>s.iter?12:0);};
   auto cost=[&](int a,int b){return score(a)+score(b)+(W[a][b]?W[a][b]+4:0);};
   int u=x,v=y,zmin=cost(x,y),mn=INT_MAX,n=0;
   int f=-1,g=-1;
   // x and y make a valid incumbent; the 2 cheapest effective scores
   // are needed only when they can improve it.
   int baseMin=s.minimum();
   s.upto(zmin-baseMin,[&](int k,int j){
    int z=score(j);mn=min(mn,z);
    if(f<0||z<score(f)){g=f;f=j;}else if(g<0||z<score(g))g=j;
   });
   assert(f>=0);
   if(g>=0&&cost(f,g)<zmin){u=f;v=g;zmin=cost(f,g);}
   s.upto(zmin-mn,[&](int k,int j){int z=score(j);if(z<=zmin-mn)pool.emplace_back(z,j);});
   sort(pool.begin(),pool.end());
   ++pairMoves;totalPool+=pool.size();int rv=ruleMode?s.ruleviol(u,v):0;
   for(int i=0;i<int(pool.size());i++){
    if(i+1==int(pool.size())||pool[i].first+pool[i+1].first>zmin)break;
    for(int j=i+1;j<int(pool.size());j++){
     int lo=pool[i].first+pool[j].first;if(lo>zmin)break;
     int a=pool[i].second,b=pool[j].second;++pairsTested;
     int z=lo+(W[a][b]?W[a][b]+4:0);
     if(z<=zmin){int scoreR=ruleMode?s.ruleviol(a,b):0;if(z<zmin||scoreR<rv||(scoreR==rv&&s.rng()%++n==0)){if(z<zmin||scoreR<rv)n=1;zmin=z;rv=scoreR;u=a;v=b;}}
    }
   }
   if(ac>7&&pairMoves<=100){
    int brute=INT_MAX;for(int a=0;a<N;a++)if(!s.in[a])for(int b=a+1;b<N;b++)if(!s.in[b])brute=min(brute,cost(a,b));
    assert(brute==zmin&&cost(u,v)==brute);
   }
   s.put(u);s.put(v);
   if(!s.in[x])s.tabu[x]=s.iter+7+s.rng()%31;
   if(!s.in[y])s.tabu[y]=s.iter+7+s.rng()%31;
   if(s.E<best){best=s.E;since=0;cout<<"best "<<best<<" step "<<steps<<endl;}else since++;
   continue;
  }
  int y=-1,bm=INT_MAX,n=0,rv=INT_MAX;
  // Visit only minimal-score buckets. A tabu-only group is skipped.
  for(int q=0;q<State::BB&&y<0;q++){uint64_t t=s.top[q];while(t&&y<0){int j=64*q+__builtin_ctzll(t);t&=t-1;uint64_t b=s.bit[j];while(b&&y<0){int k=64*j+__builtin_ctzll(b);b&=b-1;for(int v=s.head[k];v>=0;v=s.nx[v]){if(v==x)continue;int newE=s.E+s.cnt[v];if(s.tabu[v]>s.iter&&newE>=best)continue;int nr=ruleMode?s.ruleviol(v):0;if(y<0||nr<rv||(nr==rv&&s.rng()%++n==0)){if(y<0||nr<rv)n=1;y=v;rv=nr;}}}}}
  if(y<0)y=x;s.put(y);s.tabu[x]=s.iter+7+s.rng()%31;
  if(s.E<best){best=s.E;since=0;cout<<"best "<<best<<" step "<<steps<<endl;}else since++;
  if(steps%200000==0&&s.E>5){vector<int>del;for(int v:s.A)if(!s.fixed[v])del.push_back(v);for(int v:del)s.del(v);auto q=saved.empty()?base:saved[s.rng()%saved.size()];for(int v:q)if(!s.fixed[v])s.put(v);
    for(int i=0;i<N;i++){s.tabu[i]=0;for(int j:nb[i])if(i<j){int d=(W[i][j]-1)/2;W[i][j]-=d;W[j][i]-=d;if(s.in[i])s.score[j]-=d;if(s.in[j])s.score[i]-=d;}}s.rebuild();}
  if(steps%100000==0)cout<<"steps "<<steps<<" current "<<s.E<<" best "<<best<<" one "<<one<<" saved "<<saved.size()<<endl;
 }
 cout<<"END steps "<<steps<<" best "<<best<<" one "<<one<<" distinct "<<saved.size()<<" rule-clean "<<ruleClean<<" exact-near "<<exactNear.size()<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<" pairMoves "<<pairMoves<<" pairTests "<<pairsTested<<" poolTotal "<<totalPool<<endl;
}
