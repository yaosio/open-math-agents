#include<bits/stdc++.h>
using namespace std;using U=uint64_t;
int permu[64],orb[64],osize[64],on;
struct Graph{
 int n,bad=0,qbad=0;int Q[64][64]{};array<U,64>A{},miss{};uint8_t C[64][64]{};int weights[64][64]{};long long cost=0,collisions=0;
 void adjust(int a,int b,int d){assert(a!=b);int i=orb[a],j=orb[b];if(i>j)swap(i,j);int target=i==j?osize[i]*(osize[i]-1)/2:osize[i]*osize[j];qbad-=max(0,target-Q[i][j]);Q[i][j]+=d;qbad+=max(0,target-Q[i][j]);int c=C[a][b],z=c+d;assert(z>=0);if(c==0){bad--;cost-=weights[a][b];miss[a]&=~(1ULL<<b);miss[b]&=~(1ULL<<a);}if(z==0){bad++;cost+=weights[a][b];miss[a]|=1ULL<<b;miss[b]|=1ULL<<a;}collisions+=z*(z-1)/2-c*(c-1)/2;C[a][b]=C[b][a]=z;}
 void make(int a,int b){assert(a!=b&&!(A[a]>>b&1));adjust(a,b,1);for(U q=A[a];q;q&=q-1)adjust(b,__builtin_ctzll(q),1);for(U q=A[b];q;q&=q-1)adjust(a,__builtin_ctzll(q),1);A[a]|=1ULL<<b;A[b]|=1ULL<<a;}
 void drop(int a,int b){assert(A[a]>>b&1);adjust(a,b,-1);for(U q=A[a]&~(1ULL<<b);q;q&=q-1)adjust(b,__builtin_ctzll(q),-1);for(U q=A[b]&~(1ULL<<a);q;q&=q-1)adjust(a,__builtin_ctzll(q),-1);A[a]&=~(1ULL<<b);A[b]&=~(1ULL<<a);}
 void init(int N,vector<pair<int,int>>E){n=N;bad=n*(n-1)/2;qbad=bad;cost=bad;collisions=0;U full=(1ULL<<n)-1;for(int i=0;i<n;i++){miss[i]=full&~(1ULL<<i);for(int j=0;j<n;j++)weights[i][j]=1;}for(auto[a,b]:E)make(a,b);}
 void verify(){int b=0;long long c=0,cl=0;for(int i=0;i<n;i++){assert(__builtin_popcountll(A[i])==8);for(int j=0;j<i;j++){int z=(A[i]>>j&1)+__builtin_popcountll(A[i]&A[j]);assert(C[i][j]==z);assert(bool(miss[i]>>j&1)==(z==0));if(!z){b++;c+=weights[i][j];}cl+=z*(z-1)/2;}}assert(b==bad&&c==cost&&cl==collisions);int qb=0;for(int i=0;i<on;i++)for(int j=i;j<on;j++){int target=i==j?osize[i]*(osize[i]-1)/2:osize[i]*osize[j];qb+=max(0,target-Q[i][j]);}assert(qb==qbad&&qbad<=bad);}
 vector<pair<int,int>>edges(){vector<pair<int,int>>E;for(int i=0;i<n;i++)for(U q=A[i]&((1ULL<<i)-1);q;q&=q-1)E.emplace_back(__builtin_ctzll(q),i);return E;}
 void save(string path){verify();auto E=edges();ofstream f(path);f<<n<<" "<<E.size()<<"\n";for(auto[a,b]:E)f<<a<<" "<<b<<"\n";}
};
struct Move{vector<pair<int,int>>D,A;};
pair<int,int>edge(int a,int b){return minmax(a,b);}
bool normalize(Graph const&g,int a,int b,int c,int d,Move&z){
 if(a==b||a==c||a==d||b==c||b==d||c==d)return false;
 z.D={edge(a,b),edge(c,d),edge(permu[a],permu[b]),edge(permu[c],permu[d])};
 z.A={edge(a,c),edge(b,d),edge(permu[a],permu[c]),edge(permu[b],permu[d])};
 sort(z.D.begin(),z.D.end());z.D.erase(unique(z.D.begin(),z.D.end()),z.D.end());sort(z.A.begin(),z.A.end());z.A.erase(unique(z.A.begin(),z.A.end()),z.A.end());
 if(z.A.size()!=z.D.size())return false;int bal[64]{};
 for(auto[u,v]:z.D){if(!(g.A[u]>>v&1))return false;bal[u]--;bal[v]--;}
 for(auto[u,v]:z.A){if(g.A[u]>>v&1)return false;bal[u]++;bal[v]++;}
 for(int b:bal)if(b)return false;return true;
}
void doMove(Graph&g,Move const&z){for(auto[a,b]:z.D)g.drop(a,b);for(auto[a,b]:z.A)g.make(a,b);}
void undo(Graph&g,Move const&z){for(auto[a,b]:z.A)g.drop(a,b);for(auto[a,b]:z.D)g.make(a,b);}
int main(int ac,char**av){int seed=atoi(av[1]);long long steps=atoll(av[2]);ifstream f(av[3]);int n,m;f>>n>>m;vector<pair<int,int>>E(m);for(auto&[a,b]:E)f>>a>>b;
 ifstream h("involution-map.txt");h>>on;for(int i=0;i<n;i++)h>>permu[i];for(int i=0;i<n;i++)h>>orb[i];for(int i=0;i<on;i++)h>>osize[i];Graph g;g.init(n,E);g.verify();mt19937 rng(seed);auto st=chrono::steady_clock::now();cout<<"initial bad "<<g.bad<<" qbad "<<g.qbad<<endl;
 auto targeted=[&](int u,int v){vector<Move>L;set<pair<vector<pair<int,int>>,vector<pair<int,int>>>>seen;
  auto add=[&](int p,int q){if(p==q||g.A[p]>>q&1)return;for(U a=g.A[p];a;a&=a-1)for(U b=g.A[q];b;b&=b-1){Move z;if(!normalize(g,p,__builtin_ctzll(a),q,__builtin_ctzll(b),z))continue;if(seen.insert({z.D,z.A}).second)L.push_back(move(z));}};
  add(u,v);for(U q=g.A[u];q;q&=q-1)add(__builtin_ctzll(q),v);for(U q=g.A[v];q;q&=q-1)add(u,__builtin_ctzll(q));return L;};
 auto pairs=[&](){vector<pair<int,int>>R,S;for(int u=0;u<n;u++)for(U q=g.miss[u]&((1ULL<<u)-1);q;q&=q-1){int v=__builtin_ctzll(q),i=orb[u],j=orb[v];if(i>j)swap(i,j);int cap=i==j?osize[i]*(osize[i]-1)/2:osize[i]*osize[j];R.emplace_back(u,v);if(g.Q[i][j]<cap)S.emplace_back(u,v);}return S.empty()?R:S;};
 Graph best=g,bestQ=g;long long eval=0;int stall=0;int tabu[64][64]{};
 for(long long it=1;it<=steps;it++){
  if(!g.bad){g.save("answer-involution-local-"+to_string(seed)+".txt");cout<<"FOUND "<<it<<" eval "<<eval<<endl;return 0;}
  auto P=pairs();auto[u,v]=P[rng()%P.size()];auto L=targeted(u,v);if(L.empty())continue;
  long long val=LLONG_MAX;int ties=0;Move choice;
  for(auto&z:L){doMove(g,z);eval++;long long q=g.qbad*20000+g.cost*100+g.collisions;bool forbid=false;for(auto[a,b]:z.A)forbid|=tabu[a][b]>it;
   if((!forbid||g.qbad<bestQ.qbad||g.bad<best.bad)&&(q<val||(q==val&&rng()%++ties==0))){choice=z;if(q<val){val=q;ties=1;}}undo(g,z);}
  if(!ties)continue;doMove(g,choice);for(auto[a,b]:choice.D)tabu[a][b]=tabu[b][a]=it+10+rng()%4;
  if(g.qbad<bestQ.qbad||(g.qbad==bestQ.qbad&&g.bad<bestQ.bad)){bestQ=g;stall=0;cout<<"best quotient "<<g.qbad<<" actual "<<g.bad<<" step "<<it<<" eval "<<eval<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;g.save("best-quotient-"+to_string(seed)+".txt");}
  if(g.bad<best.bad){best=g;cout<<"best actual "<<g.bad<<" quotient "<<g.qbad<<" step "<<it<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;g.save("best-inv-"+to_string(seed)+".txt");}
  else stall++;
  if(it%50==0){for(int a=0;a<n;a++)for(U q=g.miss[a]&((1ULL<<a)-1);q;q&=q-1){int b=__builtin_ctzll(q);g.weights[a][b]++;g.weights[b][a]++;g.cost++;}}
  if(stall>15000){g=bestQ;stall=0;memset(tabu,0,sizeof(tabu));for(int a=0;a<n;a++)for(int b=0;b<a;b++)g.weights[a][b]=g.weights[b][a]=1;g.cost=g.bad;}
  if(it%10000==0){g.verify();cout<<"step "<<it<<" best "<<best.bad<<" bestQ "<<bestQ.qbad<<" current "<<g.bad<<"/"<<g.qbad<<" eval "<<eval<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;}
 }
 cout<<"END best "<<best.bad<<" bestQ "<<bestQ.qbad<<" eval "<<eval<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
