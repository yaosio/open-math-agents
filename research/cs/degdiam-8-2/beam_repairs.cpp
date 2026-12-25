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
struct Candidate { int bad; long long score; uint64_t hash; vector<Move> path; };
uint64_t Z[64][64];
uint64_t hash_move(Move m){return Z[m.a][m.b]^Z[m.c][m.d]^Z[m.a][m.c]^Z[m.b][m.d];}
uint64_t hash_graph(Graph&g){uint64_t h=0;for(auto[a,b]:g.edges())h^=Z[a][b];return h;}
long long score(Graph&g,int mode){
 int sum=0,maxd=0;for(int i=0;i<g.n;i++){int b=__builtin_popcountll(g.miss[i]);sum+=b*b;maxd=max(maxd,b);}
 return 10000LL*g.bad + (mode==0?g.collisions:mode==1?10*sum+g.collisions:mode==2?-10*sum+g.collisions:100*maxd+g.collisions);
}
template<class F>void targeted(Graph&g,int u,int v,F&& emit){
 auto add=[&](int p,int q){if(p==q||g.A[p]>>q&1)return;for(U a=g.A[p];a;a&=a-1)for(U b=g.A[q];b;b&=b-1){
 int x=__builtin_ctzll(a),y=__builtin_ctzll(b);Move m{p,x,q,y};if(legal(g,m))emit(m);}};
 add(u,v);for(U q=g.A[u];q;q&=q-1)add(__builtin_ctzll(q),v);for(U q=g.A[v];q;q&=q-1)add(u,__builtin_ctzll(q));
}
int main(int ac,char**av){
 int width=atoi(av[1]),depth=atoi(av[2]),seed=atoi(av[3]),mode=atoi(av[4]);long long epochs=atoll(av[5]);ifstream f(av[6]);int n,m;f>>n>>m;vector<pair<int,int>>E(m);for(auto&[a,b]:E)f>>a>>b;Graph g;g.init(n,E);g.verify();Graph global=g;mt19937_64 rng(seed);for(int i=0;i<n;i++)for(int j=0;j<i;j++)Z[i][j]=Z[j][i]=rng();auto t=chrono::steady_clock::now();
 cout<<"init "<<g.bad<<" width "<<width<<" depth "<<depth<<" mode "<<mode<<endl;
 long long ev=0;unordered_set<uint64_t> globalSeen;for(int ep=0;ep<epochs;ep++){uint64_t h=hash_graph(g);vector<Candidate> frontier={{g.bad,score(g,mode),h,{}}};unordered_set<uint64_t> seen={h};Candidate best=frontier[0];bool success=false;
 for(int d=1;d<=depth;d++){
  vector<Candidate> next;next.reserve(width*2); // max heap worst
  auto cmp=[](Candidate const&a,Candidate const&b){return a.score<b.score;};
  for(auto const&c:frontier){for(auto m:c.path)apply(g,m);
   vector<pair<int,int>> bad;for(int u=0;u<n;u++)for(U q=g.miss[u]&((1ULL<<u)-1);q;q&=q-1)bad.emplace_back(u,__builtin_ctzll(q));
   // All defects at first depth; at later depths choose a few at random, prioritizing new defects.
   shuffle(bad.begin(),bad.end(),rng);if(d>1&&bad.size()>3)bad.resize(3);
   for(auto[u,v]:bad)targeted(g,u,v,[&](Move m){
    uint64_t z=c.hash^hash_move(m);if(!seen.insert(z).second)return;apply(g,m);ev++;
    long long s=score(g,mode);
    if(next.size()<size_t(width)||s<next[0].score){Candidate p{g.bad,s,z,c.path};p.path.push_back(m);
     if(next.size()==size_t(width)){pop_heap(next.begin(),next.end(),cmp);next.pop_back();}next.push_back(p);push_heap(next.begin(),next.end(),cmp);
     if(p.bad<best.bad||(p.bad==best.bad&&p.score<best.score))best=p;
    }undo(g,m);
   });
   for(auto it=c.path.rbegin();it!=c.path.rend();++it)undo(g,*it);
  }frontier=move(next);if(frontier.empty())break;
  if(best.bad<global.bad){for(auto m:best.path)apply(g,m);global=g;g.save("beam-best-"+to_string(seed)+".txt");cout<<"BEST "<<g.bad<<" epoch "<<ep<<" depth "<<d<<" eval "<<ev<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;if(!g.bad){g.save("answer-beam-"+to_string(seed)+".txt");return 0;}success=true;break;}
 }
 if(!success){ // follow a low-damage unseen state; restart occasionally
  sort(frontier.begin(),frontier.end(),[](auto&a,auto&b){return a.score<b.score;});
  auto it=find_if(frontier.begin(),frontier.end(),[&](auto&c){return !globalSeen.count(c.hash);});
  if(it!=frontier.end()&&ep%8!=7&&it->bad<=global.bad+6){for(auto m:it->path)apply(g,m);globalSeen.insert(it->hash);}else {g=global;for(int z=0;z<2;z++){vector<Move>L;int u=rng()%n;while(!g.miss[u])u=rng()%n;int v=__builtin_ctzll(g.miss[u]);targeted(g,u,v,[&](auto m){L.push_back(m);});if(!L.empty())apply(g,L[rng()%L.size()]);}}
 }
 if(ep%5==0){g.verify();cout<<"epoch "<<ep<<" current "<<g.bad<<" global "<<global.bad<<" eval "<<ev<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;}
 }cout<<"end "<<global.bad<<endl;
}
