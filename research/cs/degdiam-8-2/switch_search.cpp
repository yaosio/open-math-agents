#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
struct Graph{
 int n,bad=0;array<U,64>A{},miss{};uint8_t C[64][64]{};int weights[64][64]{};long long cost=0,collisions=0;
 void adjust(int a,int b,int d){assert(a!=b);int c=C[a][b],z=c+d;assert(z>=0);if(c==0){bad--;cost-=weights[a][b];miss[a]&=~(1ULL<<b);miss[b]&=~(1ULL<<a);}if(z==0){bad++;cost+=weights[a][b];miss[a]|=1ULL<<b;miss[b]|=1ULL<<a;}collisions+=z*(z-1)/2-c*(c-1)/2;C[a][b]=C[b][a]=z;}
 void make(int a,int b){assert(a!=b&&!(A[a]>>b&1));adjust(a,b,1);for(U q=A[a];q;q&=q-1)adjust(b,__builtin_ctzll(q),1);for(U q=A[b];q;q&=q-1)adjust(a,__builtin_ctzll(q),1);A[a]|=1ULL<<b;A[b]|=1ULL<<a;}
 void drop(int a,int b){assert(A[a]>>b&1);adjust(a,b,-1);for(U q=A[a]&~(1ULL<<b);q;q&=q-1)adjust(b,__builtin_ctzll(q),-1);for(U q=A[b]&~(1ULL<<a);q;q&=q-1)adjust(a,__builtin_ctzll(q),-1);A[a]&=~(1ULL<<b);A[b]&=~(1ULL<<a);}
 void init(int N,vector<pair<int,int>>E){n=N;bad=n*(n-1)/2;cost=bad;collisions=0;U full=(1ULL<<n)-1;for(int i=0;i<n;i++){miss[i]=full&~(1ULL<<i);for(int j=0;j<n;j++)weights[i][j]=1;}for(auto[a,b]:E)make(a,b);}
 void verify(){int b=0;long long c=0,cl=0;for(int i=0;i<n;i++){assert(__builtin_popcountll(A[i])==8);for(int j=0;j<i;j++){int z=(A[i]>>j&1)+__builtin_popcountll(A[i]&A[j]);assert(C[i][j]==z);assert(bool(miss[i]>>j&1)==(z==0));if(!z){b++;c+=weights[i][j];}cl+=z*(z-1)/2;}}assert(b==bad&&c==cost&&cl==collisions);}
 vector<pair<int,int>>edges(){vector<pair<int,int>>E;for(int i=0;i<n;i++)for(U q=A[i]&((1ULL<<i)-1);q;q&=q-1)E.emplace_back(__builtin_ctzll(q),i);return E;}
 void save(string path){verify();auto E=edges();ofstream f(path);f<<n<<" "<<E.size()<<"\n";for(auto[a,b]:E)f<<a<<" "<<b<<"\n";}
};
struct Move{int a,b,c,d;}; // delete ab, cd, add ac, bd
void apply(Graph&g,Move m){g.drop(m.a,m.b);g.drop(m.c,m.d);g.make(m.a,m.c);g.make(m.b,m.d);}
void undo(Graph&g,Move m){g.drop(m.a,m.c);g.drop(m.b,m.d);g.make(m.a,m.b);g.make(m.c,m.d);}
bool legal(Graph const&g,Move m){auto[a,b,c,d]=m;return a!=b&&a!=c&&a!=d&&b!=c&&b!=d&&c!=d&&(g.A[a]>>b&1)&&(g.A[c]>>d&1)&&!(g.A[a]>>c&1)&&!(g.A[b]>>d&1);}
int main(int ac,char**av){
 int mode=atoi(av[1]),seed=atoi(av[2]);long long steps=atoll(av[3]);ifstream f(av[4]);int n,m;f>>n>>m;vector<pair<int,int>>E(m);for(auto&[a,b]:E)f>>a>>b;Graph g;g.init(n,E);g.verify();mt19937 rng(seed);auto t=chrono::steady_clock::now();
 cout<<"initial bad "<<g.bad<<" collisions "<<g.collisions<<endl;
 auto targeted=[&](int u,int v){vector<Move>L;unordered_set<uint64_t>seen;
  auto add=[&](int p,int q){if(p==q||g.A[p]>>q&1)return;for(U a=g.A[p];a;a&=a-1)for(U b=g.A[q];b;b&=b-1){int x=__builtin_ctzll(a),y=__builtin_ctzll(b);Move m{p,x,q,y};if(!legal(g,m))continue;
    int e0=min(p,x)*64+max(p,x),e1=min(q,y)*64+max(q,y),e2=min(p,q)*64+max(p,q),e3=min(x,y)*64+max(x,y);
    uint64_t key=uint64_t(min(e0,e1))<<36|uint64_t(max(e0,e1))<<24|uint64_t(min(e2,e3))<<12|max(e2,e3);
    if(seen.insert(key).second)L.push_back(m);
   }};
  add(u,v);for(U q=g.A[u];q;q&=q-1)add(__builtin_ctzll(q),v);for(U q=g.A[v];q;q&=q-1)add(u,__builtin_ctzll(q));return L;
 };
 auto badpairs=[&](){vector<pair<int,int>>R;for(int i=0;i<n;i++)for(U q=g.miss[i]&((1ULL<<i)-1);q;q&=q-1)R.emplace_back(i,__builtin_ctzll(q));return R;};
 if(mode==0){
  int best=g.bad,bt=g.bad;long long count=0,targetcount=0;
  for(int i=0;i<m;i++)for(int j=0;j<i;j++){auto[a,b]=E[i];auto[c,d]=E[j];for(int k=0;k<2;k++){Move x{a,b,c,d};if(legal(g,x)){apply(g,x);best=min(best,g.bad);undo(g,x);count++;}swap(c,d);}}
  for(auto[u,v]:badpairs())for(auto x:targeted(u,v)){apply(g,x);bt=min(bt,g.bad);undo(g,x);targetcount++;}
  g.verify();cout<<"all legal switches "<<count<<" best "<<best<<" targeted evaluations "<<targetcount<<" best "<<bt<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;
 }
 if(mode==2){
  long long accepted=0;for(long long it=0;it<steps;it++){int a=rng()%n,c=rng()%n;if(a==c)continue;auto q=g.A[a],r=g.A[c];int k=rng()%8,l=rng()%8;while(k--)q&=q-1;while(l--)r&=r-1;Move x{a,__builtin_ctzll(q),c,__builtin_ctzll(r)};if(!legal(g,x))continue;apply(g,x);g.verify();undo(g,x);g.verify();accepted++;}
  cout<<"verified apply/undo "<<accepted<<" legal random switches"<<endl;return 0;
 }
 Graph best=g;long long evaluated=0;int stall=0;int tabu[64][64]{};long long tenure=7;
 for(long long it=1;it<=steps;it++){
  if(!g.bad){g.save("answer-"+to_string(seed)+".txt");cout<<"FOUND "<<it<<" "<<evaluated<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;return 0;}
  auto BP=badpairs();auto[u,v]=BP[rng()%BP.size()];auto L=targeted(u,v);if(L.empty())continue;
  long long bestval=LLONG_MAX;Move choice{};int ties=0;
  for(auto x:L){apply(g,x);evaluated++;long long value=g.cost*100+g.collisions;bool forbid=tabu[x.a][x.c]>it||tabu[x.b][x.d]>it;
   if((!forbid||g.bad<best.bad)&&(value<bestval||(value==bestval&&rng()%++ties==0))){choice=x;if(value<bestval){bestval=value;ties=1;}}
   undo(g,x);
  }
  if(!ties)continue;
  apply(g,choice);tabu[choice.a][choice.b]=tabu[choice.b][choice.a]=it+tenure+rng()%6;tabu[choice.c][choice.d]=tabu[choice.d][choice.c]=it+tenure+rng()%6;
  if(g.bad<best.bad){best=g;stall=0;cout<<"best "<<best.bad<<" step "<<it<<" eval "<<evaluated<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;g.save("best-"+to_string(seed)+".txt");}
  else stall++;
  if(it%50==0){for(auto[a,b]:badpairs()){g.weights[a][b]++;g.weights[b][a]++;g.cost++;}}
  if(stall>20000){g=best;memset(tabu,0,sizeof(tabu));stall=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)g.weights[i][j]=g.weights[j][i]=1;g.cost=g.bad;
   // Small kicks near the best graph, still preserving degree.
   for(int k=0;k<4;k++){auto B=badpairs();if(B.empty())break;auto[a,b]=B[rng()%B.size()];auto L=targeted(a,b);if(!L.empty())apply(g,L[rng()%L.size()]);}
  }
  if(it%10000==0){g.verify();cout<<"step "<<it<<" best "<<best.bad<<" current "<<g.bad<<" eval "<<evaluated<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
 }
 cout<<"END best "<<best.bad<<" eval "<<evaluated<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
}
