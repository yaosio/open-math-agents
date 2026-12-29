// Exact maximum-independent-set decision on small candidate unions.
// Reductions: degree 0/1, simplicial degree2, fold nonadjacent degree2,
// closed-neighborhood dominance; greedy clique-cover upper bound.
// All reductions preserve decision and reconstruct an actual witness.
#include<bits/stdc++.h>
using namespace std;constexpr int M=256;using Bits=bitset<M>;
struct Graph{array<Bits,M> a;Bits alive;};
int F[2187][7];int N,sec;uint64_t nodes=0,iso=0,leaf=0,tri=0,folds=0,dom=0,cover=0;auto start=chrono::steady_clock::now();FILE*trace=nullptr;void op(int c,int v=-1,int u=-1,int w=-1){if(!trace)return;fputc(c,trace);if(v>=0)fputc(v,trace);if(u>=0)fputc(u,trace);if(w>=0)fputc(w,trace);}
int first(const Bits&b){for(int i=0;i<N;i++)if(b[i])return i;return -1;}
int maxdegree(const Graph&G,Bits P){int best=-1,bd=-1;for(int i=0;i<N;i++)if(P[i]){int d=(G.a[i]&P).count();if(d>bd)bd=d,best=i;}return best;}
vector<vector<int>> cliquecover(const Graph&G){Bits P=G.alive;vector<vector<int>>groups;while(P.any()){groups.emplace_back();Bits Q=P;while(Q.any()){int v=maxdegree(G,Q);groups.back().push_back(v);P.reset(v);Q&=G.a[v];}}return groups;}

bool solve(Graph G,int need,vector<int>&S){
 if((++nodes&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec)throw 1;
 if(need<=0){op('S');return true;}if(int(G.alive.count())<need){op('C');return false;}
 for(int v=0;v<N;v++)if(G.alive[v]){
  Bits q=G.a[v]&G.alive;int d=q.count();
  if(d<=1){op('I',v);if(!d)++iso;else ++leaf;G.alive&=~q;G.alive.reset(v);if(solve(G,need-1,S)){S.push_back(v);return true;}return false;}
  if(d==2){int u=first(q);q.reset(u);int w=first(q);
   if(G.a[u][w]){op('I',v);++tri;G.alive.reset(v);G.alive.reset(u);G.alive.reset(w);if(solve(G,need-1,S)){S.push_back(v);return true;}return false;}
   op('F',v,u,w);++folds;Bits z=(G.a[u]|G.a[w])&G.alive;z.reset(v);z.reset(u);z.reset(w);G.alive.reset(u);G.alive.reset(w);
   for(int j=0;j<N;j++)if(G.alive[j])G.a[j].set(v,z[j]);
   G.a[v]=z;
   if(!solve(G,need-1,S))return false;
   auto it=find(S.begin(),S.end(),v);
   if(it==S.end())S.push_back(v);else{*it=u;S.push_back(w);}return true;
  }
 }
 // Closed-neighborhood dominance: if N[u] subset N[v], remove v.
 for(int u=0;u<N;u++)if(G.alive[u]){
  Bits a=G.a[u]&G.alive;a.set(u);for(int v=0;v<N;v++)if(v!=u&&a[v]){
   Bits b=G.a[v]&G.alive;b.set(v);
   if((a&~b).none()){op('D',u,v);++dom;G.alive.reset(v);return solve(G,need,S);}
  }
 }
 auto groups=cliquecover(G);if(int(groups.size())<need){++cover;op('K');if(trace){fputc(groups.size(),trace);for(auto&q:groups){fputc(q.size(),trace);for(int v:q)fputc(v,trace);}}return false;}
 int v=maxdegree(G,G.alive);op('B',v);Graph H=G;H.alive&=~G.a[v];H.alive.reset(v);if(solve(H,need-1,S)){S.push_back(v);return true;}
 G.alive.reset(v);return solve(G,need,S);
}
int main(int ac,char**av){sec=atoi(av[1]);int target=ac>2?atoi(av[2]):100;cin>>N;assert(N<=255);if(ac>3){trace=fopen(av[3],"wb");assert(trace);}vector<int>W(N);for(int i=0;i<N;i++)cin>>W[i];
 auto hd=[](int x,int y){int z=0;for(int j=0;j<7;j++)z+=x%3!=y%3,x/=3,y/=3;return z;};
 Graph G;for(int i=0;i<N;i++){G.alive.set(i);for(int j=0;j<i;j++)if(hd(W[i],W[j])<3)G.a[i].set(j),G.a[j].set(i);}
 vector<int>S;try{bool ok=solve(G,target,S);cout<<(ok?"ANSWER":"UNSAT");if(ok){assert(S.size()>=size_t(target));S.resize(target);for(int i=0;i<target;i++)for(int j=0;j<i;j++)assert(hd(W[S[i]],W[S[j]])>=3);for(int v:S)cout<<" "<<W[v];cout<<"\n";}}
 catch(int){cout<<"CAP";}
 cout<<" nodes "<<nodes<<" iso "<<iso<<" leaf "<<leaf<<" tri "<<tri<<" fold "<<folds<<" dominance "<<dom<<" cover "<<cover<<" sec "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";if(trace)fclose(trace);
}
